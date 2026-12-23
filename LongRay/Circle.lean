/-
The long circle (π-Base S196).
-/
import LongRay.Chart

open Set Filter Topology unitInterval

namespace LongRay

/-! ### Fixed points on the long ray -/

theorem exists_fixed_of_le (f : LongRay → LongRay) (hf : Continuous f) {x : LongRay}
    (hx : f x ≤ x) : ∃ y, f y = y := by
  obtain ⟨y, -, hy⟩ := (isPreconnected_univ (α := LongRay)).intermediate_value₂
    (mem_univ ⊥) (mem_univ x) continuous_id.continuousOn hf.continuousOn (bot_le : id ⊥ ≤ f ⊥) hx
  exact ⟨y, hy.symm⟩

theorem exists_fixed (f : LongRay → LongRay) (hf : Continuous f) : ∃ y, f y = y := by
  by_cases h : ∃ x, f x ≤ x
  · obtain ⟨x, hx⟩ := h; exact exists_fixed_of_le f hf hx
  · push Not at h
    obtain ⟨u, m, -, -, hv⟩ := exists_closing f (fun x => (h x).le) ⊥
    have h1 := (hv (fun x => x) fun x => ⟨le_rfl, (h x).le⟩).1
    have h2 := (hv f fun x => ⟨(h x).le, le_rfl⟩).1
    exact ⟨m, tendsto_nhds_unique ((hf.tendsto m).comp h1) h2⟩

instance : NoMaxOrder W := ⟨fun a => by
  obtain ⟨b, hb⟩ := exists_gt_W (countable_singleton a); exact ⟨b, hb a rfl⟩⟩

/-- The next ordinal point. -/
noncomputable def next (x : LongRay) : LongRay := mk (Order.succ x.1) z

theorem lt_next (x : LongRay) : x < next x :=
  mk_lt_mk.2 (Or.inl (Order.lt_succ x.1))

theorem fst_le {x y : LongRay} (h : x ≤ y) : x.1 ≤ y.1 := by
  rcases (mk_le_mk (a := x.1) (b := y.1) (s := x.2) (t := y.2)).1 h with h | h
  exacts [h.le, h.1.le]

theorem next_mono : Monotone next := fun x y h => by
  rcases eq_or_lt_of_le (Order.succ_le_succ (fst_le h)) with h | h
  · exact (mk_le_mk.2 (Or.inr ⟨h, le_rfl⟩))
  · exact (mk_le_mk.2 (Or.inl h))

/-! ### A canonical point in each interval -/

open Classical in
/-- The first point of `(a,b)` for a fixed well-ordering of the long ray. -/
noncomputable def mid (a b : LongRay) : LongRay :=
  if h : (Ioo a b).Nonempty then
    (WellOrderingRel.isWellOrder (α := LongRay)).wf.min (Ioo a b) h else a

theorem mid_mem {a b : LongRay} (h : a < b) : mid a b ∈ Ioo a b := by
  have hne : (Ioo a b).Nonempty := exists_between h
  rw [mid, dite_eq_left hne]
  exact WellFounded.min_mem _ _ hne

theorem mid_min {a b x : LongRay} (hx : x ∈ Ioo a b) : ¬ WellOrderingRel x (mid a b) := by
  have hne : (Ioo a b).Nonempty := ⟨x, hx⟩
  rw [mid, dite_eq_left hne]
  exact WellFounded.not_lt_min _ _ hx

theorem mid_disjoint {x y a b : LongRay} (hxb : x < b) (hby : b ≤ y) (hxa : x ≤ a) (hay : a < y) :
    mid x b ≤ mid a y := by
  by_contra! h
  have h1 := mid_mem hay
  have h2 := mid_mem hxb
  have h3 : mid a y ∈ Ioo x b := ⟨hxa.trans_lt h1.1, h.trans h2.2⟩
  have h4 : mid x b ∈ Ioo a y := ⟨h1.1.trans h, h2.2.trans_le hby⟩
  rcases trichotomous_of (WellOrderingRel (α := LongRay)) (mid a y) (mid x b) with h' | h' | h'
  · exact mid_min h3 h'
  · exact absurd h' h.ne
  · exact mid_min h4 h'

end LongRay

namespace LongCircle

open LongRay

/-- The continuous bijection from the long ray onto the long circle. -/
def q (x : LongRay) : LongCircle := Quot.mk _ (x : ClosedLongRay)

/-- Its (discontinuous) inverse. -/
noncomputable def ret : LongCircle → LongRay :=
  Quot.lift (fun x : ClosedLongRay => WithTop.untopD ⊥ x) (by
    rintro x y ⟨rfl, rfl⟩; rfl)

theorem ret_q (x : LongRay) : ret (q x) = x := rfl

theorem mk_top : (Quot.mk _ (⊤ : ClosedLongRay) : LongCircle) = q ⊥ :=
  (Quot.sound ⟨rfl, rfl⟩ : (Quot.mk _ (⊥ : ClosedLongRay) : LongCircle) = Quot.mk _ ⊤).symm

theorem q_ret (y : LongCircle) : q (ret y) = y := by
  induction y using Quot.ind with
  | mk x =>
    induction x using WithTop.recTopCoe with
    | top => exact mk_top.symm
    | coe x => rfl

theorem q_injective : Function.Injective q := fun x y h => by
  rw [← ret_q x, h, ret_q]

theorem q_surjective : Function.Surjective q := fun y => ⟨_, q_ret y⟩

theorem isOpen_coe_image {V : Set LongRay} (hV : IsOpen V) :
    IsOpen ((↑) '' V : Set ClosedLongRay) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc⟩ := exists_gt x
  rcases eq_bot_or_bot_lt x with rfl | hx0
  · obtain ⟨d, hd, hd'⟩ := exists_Ico_subset_of_mem_nhds (hV.mem_nhds hx) ⟨c, hc⟩
    filter_upwards [Iio_mem_nhds (WithTop.coe_lt_coe.2 hd)] with y hy
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.1 
      (show y ≠ (⊤ : ClosedLongRay) from (lt_of_lt_of_le (mem_Iio.1 hy) le_top).ne)
    exact ⟨y, hd' ⟨bot_le, WithTop.coe_lt_coe.1 hy⟩, rfl⟩
  · obtain ⟨l, r, ⟨hl, hr⟩, h⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨⊥, hx0⟩ ⟨c, hc⟩).1
      (hV.mem_nhds hx)
    filter_upwards [Ioo_mem_nhds (WithTop.coe_lt_coe.2 hl) (WithTop.coe_lt_coe.2 hr)] with y hy
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.1 (lt_of_lt_of_le hy.2 le_top).ne
    exact ⟨y, h ⟨WithTop.coe_lt_coe.1 hy.1, WithTop.coe_lt_coe.1 hy.2⟩, rfl⟩

theorem continuous_coe : Continuous ((↑) : LongRay → ClosedLongRay) := by
  refine OrderTopology.continuous_iff.2 fun a => ⟨?_, ?_⟩
  · induction a using WithTop.recTopCoe with
    | top => simp
    | coe a => convert isOpen_Ioi (a := a) using 1; ext x; simp
  · induction a using WithTop.recTopCoe with
    | top => simp
    | coe a => convert isOpen_Iio (a := a) using 1; ext x; simp

theorem continuous_q : Continuous q := continuous_quot_mk.comp continuous_coe

/-- Open sets of the long circle, seen in the long ray. -/
theorem isOpen_iff (U : Set LongCircle) :
    IsOpen U ↔ IsOpen (q ⁻¹' U) ∧ (q ⊥ ∈ U → ∃ c, ∀ x, c < x → q x ∈ U) := by
  constructor
  · intro hU
    refine ⟨hU.preimage continuous_q, fun h => ?_⟩
    have h1 : IsOpen (Quot.mk _ ⁻¹' U : Set ClosedLongRay) := hU.preimage continuous_quot_mk
    have h2 : (⊤ : ClosedLongRay) ∈ (Quot.mk _ ⁻¹' U : Set ClosedLongRay) := by
      change Quot.mk _ _ ∈ U; rw [mk_top]; exact h
    obtain ⟨c, hc, hc'⟩ := nhds_top_basis.mem_iff.1 (h1.mem_nhds h2)
    obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hc)
    exact ⟨c, fun x hx => hc' (WithTop.coe_lt_coe.2 hx)⟩
  · rintro ⟨h1, h2⟩
    change IsOpen (Quot.mk _ ⁻¹' U : Set ClosedLongRay)
    by_cases h : q ⊥ ∈ U
    · obtain ⟨c, hc⟩ := h2 h
      have : (Quot.mk _ ⁻¹' U : Set ClosedLongRay) = (↑) '' (q ⁻¹' U) ∪ Ioi (c : ClosedLongRay) := by
        ext x
        induction x using WithTop.recTopCoe with
        | top => simp [mem_preimage, mk_top, h]
        | coe x =>
          constructor
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
          · rintro (⟨y, hy, hxy⟩ | hx)
            · rw [← WithTop.coe_injective hxy]; exact hy
            · exact hc x (WithTop.coe_lt_coe.1 hx)
      rw [this]; exact (isOpen_coe_image h1).union isOpen_Ioi
    · have : (Quot.mk _ ⁻¹' U : Set ClosedLongRay) = (↑) '' (q ⁻¹' U) := by
        ext x
        induction x using WithTop.recTopCoe with
        | top => simp [mem_preimage, mk_top, h]
        | coe x =>
          constructor
          · intro hx; exact ⟨x, hx, rfl⟩
          · rintro ⟨y, hy, hxy⟩
            rw [← WithTop.coe_injective hxy]; exact hy
      rw [this]; exact isOpen_coe_image h1

theorem isOpen_ret_preimage {V : Set LongRay} (hV : IsOpen V)
    (h : ⊥ ∈ V → ∃ c, ∀ x, c < x → x ∈ V) : IsOpen (ret ⁻¹' V) :=
  (isOpen_iff _).2 ⟨hV, h⟩

instance : T2Space LongCircle := by
  have key : ∀ a b : LongRay, a < b → ∃ u v : Set LongCircle, IsOpen u ∧ IsOpen v ∧
      q a ∈ u ∧ q b ∈ v ∧ Disjoint u v := by
    intro a b hab
    obtain ⟨m, h1, h2⟩ := exists_between hab
    obtain ⟨c, hc⟩ := exists_gt b
    refine ⟨ret ⁻¹' (Iio m ∪ Ioi c), ret ⁻¹' Ioo m c, ?_, ?_, Or.inl h1, ⟨h2, hc⟩, ?_⟩
    · exact isOpen_ret_preimage (isOpen_Iio.union isOpen_Ioi) fun _ => ⟨c, fun x hx => Or.inr hx⟩
    · exact isOpen_ret_preimage isOpen_Ioo fun h => absurd h.1 not_lt_bot
    · refine Disjoint.preimage _ (disjoint_left.2 ?_)
      rintro x (h | h) h'
      · exact lt_asymm h h'.1
      · exact lt_asymm h h'.2
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := q_surjective x
  obtain ⟨b, rfl⟩ := q_surjective y
  rcases lt_trichotomy a b with h | h | h
  · exact key a b h
  · exact absurd (congrArg q h) hxy
  · obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := key b a h
    exact ⟨v, u, hv, hu, h2, h1, h3.symm⟩

theorem continuousOn_ret : ContinuousOn ret {q ⊥}ᶜ := by
  rw [continuousOn_open_iff isOpen_compl_singleton]
  intro V hV
  have : {q ⊥}ᶜ ∩ ret ⁻¹' V = ret ⁻¹' (V \ {⊥}) := by
    ext y
    obtain ⟨a, rfl⟩ := q_surjective y
    simp [q_injective.eq_iff, ret_q, and_comm]
  rw [this]
  exact isOpen_ret_preimage (hV.sdiff isClosed_singleton) fun h => absurd rfl h.2

/-- Lemma 1: a map from a compact second countable Hausdorff space into the long circle lands in
an arc. -/
theorem exists_arc {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] (f : K → LongCircle) (hf : Continuous f) :
    ∃ c, ∀ k, ret (f k) ≤ c := by
  let O : Set K := f ⁻¹' {q ⊥}ᶜ
  have hO : IsOpen O := isOpen_compl_singleton.preimage hf
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  have : SigmaCompactSpace O := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hg : Continuous fun k : O => ret (f k) :=
    continuousOn_ret.comp_continuous (hf.comp continuous_subtype_val) fun k => k.2
  obtain ⟨c, hc⟩ := exists_bound_sigma (isSigmaCompact_range hg)
  refine ⟨c, fun k => ?_⟩
  by_cases hk : k ∈ O
  · exact hc _ ⟨⟨k, hk⟩, rfl⟩
  · have : f k = q ⊥ := by simpa [O] using hk
    rw [this, ret_q]; exact bot_le

/-- A map into an arc lifts continuously to the long ray. -/
theorem continuous_lift {K : Type*} [TopologicalSpace K] (f : K → LongCircle) (hf : Continuous f)
    (c : LongRay) (hc : ∀ k, ret (f k) ≤ c) : Continuous fun k => ret (f k) := by
  have : CompactSpace (Iic c) := isCompact_iff_compactSpace.1 (isCompact_Iic c)
  have he : Topology.IsClosedEmbedding fun x : Iic c => q x :=
    Continuous.isClosedEmbedding (continuous_q.comp continuous_subtype_val)
      (q_injective.comp Subtype.val_injective)
  have : Continuous fun k => (⟨ret (f k), hc k⟩ : Iic c) := by
    rw [he.isInducing.continuous_iff]
    exact hf.congr fun k => (q_ret _).symm
  exact continuous_subtype_val.comp this

/-! ### The properties -/

theorem seqCompact : SeqCompactSpace LongCircle := by
  refine ⟨fun u _ => ?_⟩
  obtain ⟨a, -, φ, hφ, h⟩ := isSeqCompact_univ (X := LongRay) (x := fun n => ret (u n))
    (fun _ => trivial)
  exact ⟨q a, trivial, φ, hφ, ((continuous_q.tendsto a).comp h).congr fun n => q_ret _⟩

theorem fixedPointProperty : FixedPointProperty LongCircle := by
  intro f
  by_cases hp : f (q ⊥) = q ⊥
  · exact ⟨_, hp⟩
  have hfq : Continuous fun x => f (q x) := f.continuous.comp continuous_q
  -- bound near the end of the ray
  obtain ⟨d, hd⟩ := exists_gt (ret (f (q ⊥)))
  have hV : IsOpen (ret ⁻¹' Ioo ⊥ d) :=
    isOpen_ret_preimage isOpen_Ioo fun h => absurd h.1 (lt_irrefl _)
  have hmem : f (q ⊥) ∈ ret ⁻¹' Ioo ⊥ d := by
    refine ⟨bot_lt_iff_ne_bot.2 fun h => hp ?_, hd⟩
    rw [← q_ret (f (q ⊥)), h]
  obtain ⟨c₀, hc₀⟩ := ((isOpen_iff _).1 (hV.preimage f.continuous)).2 hmem
  -- bound on the compact part
  obtain ⟨b, hb⟩ := exists_gt c₀
  have hb0 : ⊥ < b := bot_le.trans_lt hb
  obtain ⟨c₁, hc₁⟩ := exists_arc (fun t : I => f (q (un b hb0 t)))
    (hfq.comp ((continuous_un b hb0).comp continuous_subtype_val))
  have hbd : ∀ x, ret (f (q x)) ≤ max d c₁ := by
    intro x
    rcases le_or_gt x b with h | h
    · have := hc₁ ⟨co b hb0 x, co_mem b hb0 x⟩
      simp only [un_co b hb0 h] at this
      exact this.trans (le_max_right _ _)
    · exact (hc₀ x (hb.trans h)).2.le.trans (le_max_left _ _)
  obtain ⟨y, hy⟩ := exists_fixed (fun x => ret (f (q x))) (continuous_lift _ hfq _ hbd)
  exact ⟨q y, by rw [← q_ret (f (q y))]; exact congrArg q hy⟩

theorem not_homogeneous : ¬ Homogeneous LongCircle := by
  intro h
  obtain ⟨s, hs⟩ := exists_gt (⊥ : LongRay)
  obtain ⟨φ, hφ⟩ := h (q s) (q ⊥)
  -- countable base at `q s`
  have h1 : (𝓝 (q s)).IsCountablyGenerated := by
    have h2 : 𝓝 (q s) = (𝓝 s).map q := by
      refine le_antisymm ?_ (continuous_q.tendsto s)
      intro N hN
      obtain ⟨V, hV, hVo, hsV⟩ := mem_nhds_iff.1 (mem_map.1 hN)
      have ho : IsOpen (ret ⁻¹' (V \ {⊥})) :=
        isOpen_ret_preimage (hVo.sdiff isClosed_singleton) fun h => absurd rfl h.2
      refine mem_of_superset (ho.mem_nhds ⟨hsV, hs.ne'⟩) fun y hy => ?_
      rw [← q_ret y]; exact hV hy.1
    rw [h2]; infer_instance
  have h3 : (𝓝 (q ⊥)).IsCountablyGenerated := by
    rw [← hφ, ← φ.map_nhds_eq]; infer_instance
  obtain ⟨N, hN⟩ := (𝓝 (q ⊥)).exists_antitone_basis
  have h4 : ∀ n, ∃ c, ∀ x, c < x → q x ∈ N n := by
    intro n
    obtain ⟨V, hV, hVo, hp⟩ := mem_nhds_iff.1 (hN.1.mem_of_mem (i := n) trivial)
    obtain ⟨c, hc⟩ := ((isOpen_iff V).1 hVo).2 hp
    exact ⟨c, fun x hx => hV (hc x hx)⟩
  choose c hc using h4
  obtain ⟨d, hd⟩ := exists_gt_seq c
  let e := max d s
  have hW : ret ⁻¹' (Iio s ∪ Ioi e) ∈ 𝓝 (q ⊥) :=
    (isOpen_ret_preimage (isOpen_Iio.union isOpen_Ioi) fun _ =>
      ⟨e, fun x hx => Or.inr hx⟩).mem_nhds (Or.inl hs)
  obtain ⟨n, -, hn⟩ := hN.1.mem_iff.1 hW
  rcases hn (hc n e ((hd n).trans_le (le_max_left _ _))) with h5 | h5
  · exact absurd h5 (not_lt.2 (le_max_right d s))
  · exact absurd h5 (lt_irrefl e)

theorem weaklyContractible : WeaklyContractible LongCircle := by
  refine ⟨⟨q ⊥⟩, fun n f => ?_⟩
  obtain ⟨c, hc⟩ := exists_arc f f.continuous
  let g : C(UnitSphere n, LongRay) := ⟨_, continuous_lift f f.continuous c hc⟩
  have h : f = (⟨q, continuous_q⟩ : C(LongRay, LongCircle)).comp g :=
    ContinuousMap.ext fun x => (q_ret _).symm
  rw [h]
  exact (nullhomotopic g).comp_right _

theorem simplyConnected : SimplyConnectedSpace LongCircle := by
  have : PathConnectedSpace LongCircle := q_surjective.pathConnectedSpace continuous_q
  refine simply_connected_iff_paths_homotopic'.2 ⟨inferInstance, fun {x y} p₁ p₂ => ?_⟩
  obtain ⟨c₁, h₁⟩ := exists_arc p₁ p₁.continuous
  obtain ⟨c₂, h₂⟩ := exists_arc p₂ p₂.continuous
  let g₁ : Path (ret x) (ret y) :=
    ⟨⟨_, continuous_lift p₁ p₁.continuous c₁ h₁⟩, by simp, by simp⟩
  let g₂ : Path (ret x) (ret y) :=
    ⟨⟨_, continuous_lift p₂ p₂.continuous c₂ h₂⟩, by simp, by simp⟩
  obtain ⟨H⟩ := path_homotopic g₁ g₂
  have e₁ : p₁ = (g₁.map continuous_q).cast (q_ret x).symm (q_ret y).symm := by
    ext t; exact (q_ret _).symm
  have e₂ : p₂ = (g₂.map continuous_q).cast (q_ret x).symm (q_ret y).symm := by
    ext t; exact (q_ret _).symm
  refine ⟨{ toFun := fun a => q (H a)
            continuous_toFun := continuous_q.comp H.continuous
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · rw [H.apply_zero]; exact q_ret _
  · rw [H.apply_one]; exact q_ret _
  · have := H.eq_fst s ht
    change q (H (s, t)) = p₁ t
    rw [this]; exact q_ret _

theorem weaklyLocallySimplyConnected : WeaklyLocallySimplyConnected LongCircle := by
  intro x
  have := simplyConnected
  exact ⟨univ, univ_mem, (Homeomorph.Set.univ LongCircle).toHomotopyEquiv.simplyConnectedSpace⟩

theorem not_semilocallyContractible : ¬ SemilocallyContractible LongCircle := by
  intro h
  obtain ⟨U, hU, y, ⟨K⟩⟩ := h (q ⊥)
  obtain ⟨V, hVU, hV, hp⟩ := mem_nhds_iff.1 hU
  obtain ⟨c, hc⟩ := ((isOpen_iff V).1 hV).2 hp
  obtain ⟨b, hb⟩ := exists_gt c
  have hT : ∀ x : Ici b, q x ∈ U := fun x => hVU (hc x (hb.trans_le x.2))
  have hcomp : ∀ c, IsCompact ((Subtype.val : Ici b → LongRay) ⁻¹' Iic c) := by
    intro c
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact isCompact_Icc' b c
  refine instability (E := Ici b) (Z := LongCircle) Subtype.val continuous_subtype_val hcomp ?_ q
    continuous_q q_injective ?_ (fun a => K (a.2, ⟨q a.1, hT a.1⟩)) ?_ (fun e => ?_) (ret y)
    (fun e => ?_)
  · intro c
    obtain ⟨d, hd⟩ := exists_gt (max b c)
    exact ⟨⟨d, (le_max_left _ _).trans hd.le⟩, (le_max_right _ _).trans_lt hd⟩
  · intro g hg c
    obtain ⟨m, hm⟩ := exists_gt (max b c)
    have hm0 : ⊥ < m := bot_le.trans_lt hm
    obtain ⟨d, hd⟩ := exists_arc
      (fun t : I => g ⟨max b (un m hm0 t), mem_Ici.2 (le_max_left _ _)⟩)
      (hg.comp (Continuous.subtype_mk (continuous_const.max
        ((continuous_un m hm0).comp continuous_subtype_val)) _))
    refine ⟨d, fun e he => ⟨ret (g e), ?_, q_ret _⟩⟩
    have h1 := hd ⟨co m hm0 e, co_mem m hm0 _⟩
    have h2 : un m hm0 (co m hm0 e) = e :=
      un_co m hm0 (he.trans ((le_max_right _ _).trans hm.le))
    have h3 : (⟨max b (un m hm0 (co m hm0 e)), mem_Ici.2 (le_max_left _ _)⟩ : Ici b) = e :=
      Subtype.ext (by simp only [h2]; exact max_eq_right e.2)
    simp only [h3] at h1
    exact h1
  · refine K.continuous.comp (Continuous.prodMk continuous_snd (Continuous.subtype_mk ?_ _))
    exact continuous_q.comp (continuous_subtype_val.comp continuous_fst)
  · simp
  · refine ⟨ret y, mem_Iic.2 le_rfl, ?_⟩
    simp [q_ret]

theorem not_contractible : ¬ ContractibleSpace LongCircle := by
  intro h
  refine not_semilocallyContractible fun x => ⟨univ, univ_mem, ?_⟩
  exact (id_nullhomotopic LongCircle).comp_left ⟨(Subtype.val : ↥(univ : Set LongCircle) → LongCircle), continuous_subtype_val⟩

theorem not_weaklyLocallyContractible : ¬ WeaklyLocallyContractible LongCircle := by
  intro h
  refine not_semilocallyContractible fun x => ?_
  obtain ⟨U, hU, hc⟩ := h x
  exact ⟨U, hU, (id_nullhomotopic U).comp_right ⟨((↑) : U → LongCircle), continuous_subtype_val⟩⟩

theorem hasCountablePiCharacter : HasCountablePiCharacter LongCircle := by
  intro y
  obtain ⟨a, rfl⟩ := q_surjective y
  obtain ⟨B, hB⟩ := (𝓝 a).exists_antitone_basis
  refine ⟨fun n => ret ⁻¹' (interior (B n) \ {⊥}), fun n => ⟨?_, ?_⟩, fun U hU => ?_⟩
  · exact isOpen_ret_preimage (isOpen_interior.sdiff isClosed_singleton) fun h => absurd rfl h.2
  · have ha : a ∈ interior (B n) := mem_interior_iff_mem_nhds.2 (hB.1.mem_of_mem trivial)
    suffices h : (interior (B n) \ {⊥}).Nonempty by
      obtain ⟨x, hx⟩ := h; exact ⟨q x, hx⟩
    by_cases h : a = ⊥
    · subst h
      obtain ⟨c, hc⟩ := exists_gt (⊥ : LongRay)
      obtain ⟨d, hd, hd'⟩ := exists_Ico_subset_of_mem_nhds (isOpen_interior.mem_nhds ha) ⟨c, hc⟩
      obtain ⟨m, h1, h2⟩ := exists_between hd
      exact ⟨m, hd' ⟨h1.le, h2⟩, h1.ne'⟩
    · exact ⟨a, ha, h⟩
  · obtain ⟨n, -, hn⟩ := hB.1.mem_iff.1 (continuous_q.continuousAt.preimage_mem_nhds hU)
    refine ⟨n, fun y hy => ?_⟩
    rw [← q_ret y]; exact hn (interior_subset hy.1)

/-- The data used to define the monotone normality operator. -/
theorem exists_data (U : Set LongCircle) (hU : IsOpen U) (a : LongRay) (ha : q a ∈ U) :
    ∃ l r c : LongRay, (a ≠ ⊥ → l < a ∧ a < r ∧ r ≤ next a ∧ ∀ x ∈ Ioo l r, q x ∈ U) ∧
      (a = ⊥ → ⊥ < r ∧ (∀ x < r, q x ∈ U) ∧ ∀ x, c < x → q x ∈ U) := by
  have ho : q ⁻¹' U ∈ 𝓝 a := (hU.preimage continuous_q).mem_nhds ha
  by_cases h : a = ⊥
  · subst h
    obtain ⟨c, hc⟩ := ((isOpen_iff U).1 hU).2 ha
    obtain ⟨d, hd⟩ := exists_gt (⊥ : LongRay)
    obtain ⟨r, hr, hr'⟩ := exists_Ico_subset_of_mem_nhds ho ⟨d, hd⟩
    exact ⟨⊥, r, c, fun h => absurd rfl h, fun _ => ⟨hr, fun x hx => hr' ⟨bot_le, hx⟩, hc⟩⟩
  · obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := (mem_nhds_iff_exists_Ioo_subset'
      ⟨⊥, bot_lt_iff_ne_bot.2 h⟩ ⟨_, lt_next a⟩).1 ho
    exact ⟨l, min r (next a), ⊥, fun _ => ⟨hl, lt_min hr (lt_next a), min_le_right _ _,
      fun x hx => hlr ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩⟩, fun h' => absurd h' h⟩

theorem monotonicallyNormal : MonotonicallyNormal LongCircle := by
  classical
  refine ⟨inferInstance, ?_⟩
  let P : LongCircle → Set LongCircle → Prop := fun y U => IsOpen U ∧ y ∈ U
  have hd : ∀ (y : LongCircle) (U : Set LongCircle), ∃ l r c : LongRay, P y U →
      (ret y ≠ ⊥ → l < ret y ∧ ret y < r ∧ r ≤ next (ret y) ∧ ∀ x ∈ Ioo l r, q x ∈ U) ∧
      (ret y = ⊥ → ⊥ < r ∧ (∀ x < r, q x ∈ U) ∧ ∀ x, c < x → q x ∈ U) := by
    intro y U
    by_cases h : P y U
    · obtain ⟨l, r, c, h'⟩ := exists_data U h.1 (ret y) (by rw [q_ret]; exact h.2)
      exact ⟨l, r, c, fun _ => h'⟩
    · exact ⟨⊥, ⊥, ⊥, fun h' => absurd h' h⟩
  choose l r c hlrc using hd
  let M : LongCircle → Set LongCircle → Set LongRay := fun y U =>
    if ret y = ⊥ then Iio (mid ⊥ (r y U)) ∪ Ioi (next (c y U))
    else Ioo (mid (l y U) (ret y)) (mid (ret y) (r y U))
  -- the asymmetric half of the separation condition
  have key : ∀ x U y V, P x U → P y V → ret x < ret y → (M x U ∩ M y V).Nonempty →
      x ∈ V ∨ y ∈ U := by
    rintro x U y V hx hy hlt ⟨w, hw1, hw2⟩
    by_contra! hcon
    have hy0 : ret y ≠ ⊥ := (bot_le.trans_lt hlt).ne'
    obtain ⟨hly, hry, hryn, hyV⟩ := (hlrc y V hy).1 hy0
    have hw2' : w ∈ Ioo (mid (l y V) (ret y)) (mid (ret y) (r y V)) := by
      simpa only [M, ite_eq_right hy0] using hw2
    have hlx : ret x ≤ l y V := by
      by_contra! h
      exact hcon.1 (by rw [← q_ret x]; exact hyV _ ⟨h, hlt.trans hry⟩)
    by_cases hx0 : ret x = ⊥
    · obtain ⟨h1, h2, h3⟩ := (hlrc x U hx).2 hx0
      have hw1' : w ∈ Iio (mid ⊥ (r x U)) ∪ Ioi (next (c x U)) := by
        simpa only [M, ite_eq_left hx0] using hw1
      rcases hw1' with h | h
      · have hrx : r x U ≤ ret y := by
          by_contra! h'
          exact hcon.2 (by rw [← q_ret y]; exact h2 _ h')
        exact absurd (hw2'.1.trans h) (not_lt.2 (mid_disjoint h1 hrx bot_le hly))
      · have hcy : ret y ≤ c x U := by
          by_contra! h'
          exact hcon.2 (by rw [← q_ret y]; exact h3 _ h')
        have h4 : w < next (c x U) :=
          (hw2'.2.trans (mid_mem hry).2).trans_le (hryn.trans (next_mono hcy))
        exact lt_asymm h h4
    · obtain ⟨h1, h2, h3, h4⟩ := (hlrc x U hx).1 hx0
      have hw1' : w ∈ Ioo (mid (l x U) (ret x)) (mid (ret x) (r x U)) := by
        simpa only [M, ite_eq_right hx0] using hw1
      have hrx : r x U ≤ ret y := by
        by_contra! h'
        exact hcon.2 (by rw [← q_ret y]; exact h4 _ ⟨h1.trans hlt, h'⟩)
      exact absurd (hw2'.1.trans hw1'.2) (not_lt.2 (mid_disjoint h2 hrx hlx hly))
  refine ⟨fun y U => ret ⁻¹' M y U, fun y U hU hy => ?_, fun x U y V hU hx hV hy h => ?_⟩
  · have h := hlrc y U ⟨hU, hy⟩
    by_cases h0 : ret y = ⊥
    · have hM : M y U = Iio (mid ⊥ (r y U)) ∪ Ioi (next (c y U)) := ite_eq_left h0
      refine ⟨isOpen_ret_preimage (by rw [hM]; exact isOpen_Iio.union isOpen_Ioi) fun _ =>
        ⟨next (c y U), fun x hx => by rw [hM]; exact Or.inr hx⟩, ?_⟩
      change ret y ∈ M y U
      rw [hM, h0]; exact Or.inl (mid_mem (h.2 h0).1).1
    · have hM : M y U = Ioo (mid (l y U) (ret y)) (mid (ret y) (r y U)) := ite_eq_right h0
      obtain ⟨h1, h2, -, -⟩ := h.1 h0
      refine ⟨isOpen_ret_preimage (by rw [hM]; exact isOpen_Ioo) fun h' => ?_, ?_⟩
      · rw [hM] at h'; exact absurd h'.1 not_lt_bot
      · change ret y ∈ M y U
        rw [hM]; exact ⟨(mid_mem h1).2, (mid_mem h2).1⟩
  · obtain ⟨w, hw1, hw2⟩ := h
    rcases lt_trichotomy (ret x) (ret y) with h | h | h
    · exact key x U y V ⟨hU, hx⟩ ⟨hV, hy⟩ h ⟨ret w, hw1, hw2⟩
    · have : x = y := by rw [← q_ret x, h, q_ret]
      exact Or.inl (this ▸ hy)
    · exact (key y V x U ⟨hV, hy⟩ ⟨hU, hx⟩ h ⟨ret w, hw2, hw1⟩).symm

theorem _root_.MonotonicallyNormal.hereditarilyCollectionwiseNormal {X : Type*}
    [TopologicalSpace X] (h : MonotonicallyNormal X) : HereditarilyCollectionwiseNormal X := by
  obtain ⟨-, μ, h1, h2⟩ := h
  intro ι F hF
  let O : ι → Set X := fun i => (closure (⋃ j ≠ i, F j))ᶜ
  have hO : ∀ i, IsOpen (O i) := fun i => isClosed_closure.isOpen_compl
  have hFO : ∀ i, F i ⊆ O i := fun i => (hF i).subset_compl_right
  have hno : ∀ i j x, i ≠ j → x ∈ F i → x ∉ O j := fun i j x hij hx h =>
    h (subset_closure (mem_iUnion₂.2 ⟨i, hij, hx⟩))
  refine ⟨fun i => ⋃ x ∈ F i, μ x (O i), fun i => ⟨?_, fun x hx => ?_⟩, fun i j hij => ?_⟩
  · exact isOpen_biUnion fun x hx => (h1 x _ (hO i) (hFO i hx)).1
  · exact mem_biUnion hx (h1 x _ (hO i) (hFO i hx)).2
  · refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hw'
    rcases h2 x _ y _ (hO i) (hFO i hx) (hO j) (hFO j hy) ⟨w, hwx, hwy⟩ with h | h
    · exact hno i j x hij hx h
    · exact hno j i y hij.symm hy h

theorem hereditarilyCollectionwiseNormal : HereditarilyCollectionwiseNormal LongCircle :=
  monotonicallyNormal.hereditarilyCollectionwiseNormal

end LongCircle
