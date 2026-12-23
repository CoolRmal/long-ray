/-
The altered long ray (π-Base S40).
-/
import LongRay.Circle

open Set Filter Topology unitInterval

namespace LongRay

/-! ### σ-connectedness -/

/-- A connected set that meets an open set and its complement meets its frontier. -/
theorem exists_mem_frontier {X : Type*} [TopologicalSpace X] {J O : Set X} (hJ : IsPreconnected J)
    (hO : IsOpen O) (h1 : (J ∩ O).Nonempty) (h2 : (J ∩ Oᶜ).Nonempty) :
    ∃ w ∈ J, w ∈ frontier O := by
  by_contra! h
  have h3 : ∀ w ∈ J, w ∈ closure O → w ∈ O := fun w hw hwc => by
    by_contra hwO
    exact h w hw (by rw [hO.frontier_eq]; exact ⟨hwc, hwO⟩)
  obtain ⟨y, hyJ, hy⟩ := h2
  obtain ⟨w, -, hw, hw'⟩ := hJ O (closure O)ᶜ hO isClosed_closure.isOpen_compl
    (fun w hw => (em (w ∈ closure O)).imp (h3 w hw) id) h1 ⟨y, hyJ, fun h' => hy (h3 y hyJ h')⟩
  exact hw' (subset_closure hw)

/-- Sierpiński-type theorem: a connected locally compact Hausdorff space in which every point has
arbitrarily small connected neighborhoods is σ-connected. -/
theorem sigmaConnected_of {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    [LocallyCompactSpace X] (hloc : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ J ∈ 𝓝 x, IsPreconnected J ∧ J ⊆ U) :
    SigmaConnected X := by
  intro ι _ F hF hdis hcov
  have hmem : ∀ x, ∃ i, x ∈ F i := fun x => mem_iUnion.1 (hcov ▸ mem_univ x)
  have huniq : ∀ {x i j}, x ∈ F i → x ∈ F j → i = j := by
    intro x i j hi hj
    by_contra h
    exact disjoint_left.1 (hdis h) hi hj
  let G : Set X := (⋃ i, interior (F i))ᶜ
  have hGc : IsClosed G := (isOpen_iUnion fun i => isOpen_interior).isClosed_compl
  by_cases hG : G.Nonempty
  · exfalso
    have : Nonempty G := hG.to_subtype
    have : LocallyCompactSpace G := hGc.locallyCompactSpace
    obtain ⟨i, ⟨x, hxG⟩, hx⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun i => ((↑) ⁻¹' F i : Set G)) (fun i => (hF i).1.preimage continuous_subtype_val)
      (by rw [← preimage_iUnion, hcov, preimage_univ])
    have h1 : ((↑) ⁻¹' F i : Set G) ∈ 𝓝 (⟨x, hxG⟩ : G) := mem_interior_iff_mem_nhds.1 hx
    obtain ⟨U, hU, hUF⟩ := (mem_nhds_subtype _ _ _).1 h1
    obtain ⟨J, hJ, hJc, hJU⟩ := hloc x U hU
    have hJG : ∀ y ∈ J, y ∈ G → y ∈ F i := fun y hy hyG => @hUF ⟨y, hyG⟩ (hJU hy)
    have hxi : x ∉ interior (F i) := fun h => hxG (mem_iUnion.2 ⟨i, h⟩)
    have hne : ¬ J ⊆ F i := fun h => hxi (mem_interior_iff_mem_nhds.2 (mem_of_superset hJ h))
    obtain ⟨y, hyJ, hyi⟩ := not_subset.1 hne
    obtain ⟨j, hj⟩ : ∃ j, y ∈ interior (F j) := by
      by_contra h
      exact hyi (hJG y hyJ fun h' => h (mem_iUnion.1 h'))
    have hij : i ≠ j := fun h => hyi (h ▸ interior_subset hj)
    have hxJ : x ∈ J := mem_of_mem_nhds hJ
    obtain ⟨w, hwJ, hw⟩ := exists_mem_frontier hJc isOpen_interior ⟨y, hyJ, hj⟩
      ⟨x, hxJ, fun h => hxG (mem_iUnion.2 ⟨j, h⟩)⟩
    have hwj : w ∈ F j :=
      closure_minimal interior_subset (hF j).1 (frontier_subset_closure hw)
    have hwG : w ∈ G := by
      intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have : k = j := huniq (interior_subset hk) hwj
      subst this
      rw [isOpen_interior.frontier_eq] at hw
      exact hw.2 hk
    exact hij (huniq (hJG w hwJ hwG) hwj)
  · have hall : ∀ i, IsClopen (F i) := by
      intro i
      refine ⟨(hF i).1, ?_⟩
      rw [← interior_eq_iff_isOpen]
      refine subset_antisymm interior_subset fun x hx => ?_
      have : x ∈ ⋃ i, interior (F i) := by
        by_contra h; exact hG ⟨x, h⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 this
      exact huniq (interior_subset hj) hx ▸ hj
    refine ⟨fun i j => ?_⟩
    obtain ⟨x, hx⟩ := (hF i).2
    have : F j = univ := (hall j).eq_univ (hF j).2
    exact huniq hx (this ▸ mem_univ x)

theorem sigmaConnected : SigmaConnected LongRay := by
  refine sigmaConnected_of fun x U hU => ⟨U.ordConnectedComponent x, ?_, ?_, ?_⟩
  · exact ordConnectedComponent_mem_nhds.2 hU
  · exact isPreconnected_of_ordConnected inferInstance
  · exact ordConnectedComponent_subset

theorem lt_next_of_fst {x y : LongRay} (h : x.1 < y.1) : next x ≤ y := by
  rcases eq_or_lt_of_le (Order.succ_le_of_lt h) with h' | h'
  · exact mk_le_mk.2 (Or.inr ⟨h', y.2.2.1⟩)
  · exact mk_le_mk.2 (Or.inl h')

theorem mem_ordPts_or (x : LongRay) : x ∈ ordPts ∨ 0 < x.2.1 := by
  rcases eq_or_lt_of_le x.2.2.1 with h | h
  · exact Or.inl (Subtype.ext h.symm)
  · exact Or.inr h

theorem not_mem_ordPts {x : LongRay} : x ∉ ordPts ↔ 0 < x.2.1 := by
  constructor
  · intro h; exact (mem_ordPts_or x).resolve_left h
  · intro h h'
    rw [show x.2 = z from h'] at h
    exact lt_irrefl _ h

/-- The non-ordinal points beyond `α`. -/
def tail (α : W) : Set LongRay := {x | α ≤ x.1 ∧ 0 < x.2.1}

theorem isOpen_tail (α : W) : IsOpen (tail α) := by
  have : tail α = ⋃ β ∈ Ici α, Ioo (mk β z) (mk (Order.succ β) z) := by
    ext x
    simp only [mem_iUnion, mem_Ici, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x.1, h1, mk_lt_mk.2 (Or.inr ⟨rfl, h2⟩), lt_next x⟩
    · rintro ⟨β, hβ, h1, h2⟩
      rcases (mk_lt_mk (a := β) (b := x.1) (s := z) (t := x.2)).1 h1 with h | ⟨h, h'⟩
      · rcases (mk_lt_mk (a := x.1) (b := Order.succ β) (s := x.2) (t := z)).1 h2 with h3 | ⟨h3, h4⟩
        · exact absurd h (not_lt.2 (Order.lt_succ_iff.1 h3))
        · exact absurd h4 (not_lt.2 x.2.2.1)
      · subst h; exact ⟨hβ, h'⟩
  rw [this]
  exact isOpen_biUnion fun _ _ => isOpen_Ioo

theorem isClosed_ordPts : IsClosed ordPts := by
  rw [← isOpen_compl_iff]
  have : ordPtsᶜ = ⋃ α, tail α := by
    ext x
    rw [mem_compl_iff, not_mem_ordPts, mem_iUnion]
    exact ⟨fun h => ⟨x.1, le_rfl, h⟩, fun ⟨_, h⟩ => h.2⟩
  rw [this]; exact isOpen_iUnion isOpen_tail

theorem next_mem_ordPts (x : LongRay) : next x ∈ ordPts := rfl

/-- Between any point and anything larger there is a non-ordinal point with the same index. -/
theorem exists_tail_between {x y : LongRay} (h : x < y) : ∃ w, x < w ∧ w < y ∧ w ∈ tail x.1 := by
  obtain ⟨w, h1, h2⟩ := exists_between (lt_min h (lt_next x))
  refine ⟨w, h1, h2.trans_le (min_le_left _ _), fst_le h1.le, ?_⟩
  have h3 : w < next x := h2.trans_le (min_le_right _ _)
  rcases (mk_lt_mk (a := x.1) (b := w.1) (s := x.2) (t := w.2)).1 h1 with h | ⟨h, h'⟩
  · exact absurd (lt_next_of_fst h) (not_le.2 h3)
  · exact lt_of_le_of_lt x.2.2.1 h'

/-- A selection principle: from an unbounded set `S` of ordinal points and a bound `B y` for each
of its points, get a sequence of points of `S`, each beyond the bound of the previous one,
converging to an ordinal point. -/
theorem exists_run {S : Set LongRay} (hS : S ⊆ ordPts) (hub : ∀ a, ∃ y ∈ S, a < y)
    (B : LongRay → LongRay) :
    ∃ (v : ℕ → LongRay) (m : LongRay), m ∈ ordPts ∧ (∀ n, v n ∈ S) ∧
      (∀ n, B (v n) < v (n + 1)) ∧ Tendsto v atTop (𝓝 m) := by
  choose y hy hy' using hub
  let v : ℕ → LongRay := fun k => Nat.rec (y ⊥) (fun _ a => y (max a (B a))) k
  have hv : ∀ k, v (k + 1) = y (max (v k) (B (v k))) := fun k => rfl
  have hmem : ∀ n, v n ∈ S := by rintro (_ | n); exacts [hy _, hy _]
  have hmono : Monotone v := monotone_nat_of_le_succ fun k => by
    rw [hv]; exact (le_max_left _ _).trans (hy' _).le
  obtain ⟨m, -, hm⟩ := exists_lim hmono
  refine ⟨v, m, isClosed_ordPts.mem_of_tendsto hm (Eventually.of_forall fun n => hS (hmem n)),
    hmem, fun n => ?_, hm⟩
  rw [hv]; exact (le_max_right _ _).trans_lt (hy' _)

end LongRay

namespace AlteredLongRay

open LongRay

theorem ofRay_injective : Function.Injective ofRay := Option.some_injective _

theorem ofRay_ne_infty (x : LongRay) : ofRay x ≠ infty := Option.some_ne_none x

theorem cases' (y : AlteredLongRay) : y = infty ∨ ∃ x, y = ofRay x := by
  rcases y with _ | x
  exacts [Or.inl rfl, Or.inr ⟨x, rfl⟩]

theorem isOpen_iff {U : Set AlteredLongRay} : IsOpen U ↔ IsOpen (ofRay ⁻¹' U) ∧
    (infty ∈ U → ∃ α, ∀ x ∈ tail α, ofRay x ∈ U) := by
  refine and_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun α => ⟨fun h x hx => ?_, ?_⟩))
  · exact h x.1 hx.1 x.2 hx.2
  · intro h β hβ t ht; exact h (LongRay.mk β t) ⟨hβ, ht⟩

/-- Basic neighborhoods of `∞`. -/
def N (α : W) : Set AlteredLongRay := insert infty (ofRay '' tail α)

theorem ofRay_mem_N {α : W} {x : LongRay} : ofRay x ∈ N α ↔ x ∈ tail α := by
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (ofRay_ne_infty x)
    · rw [← ofRay_injective h]; exact hy
  · intro h; exact Or.inr ⟨x, h, rfl⟩

theorem isOpen_N (α : W) : IsOpen (N α) := by
  refine isOpen_iff.2 ⟨?_, fun _ => ⟨α, fun x hx => ofRay_mem_N.2 hx⟩⟩
  have : ofRay ⁻¹' N α = tail α := by ext x; exact ofRay_mem_N
  rw [this]; exact isOpen_tail α

theorem N_mem_nhds (α : W) : N α ∈ 𝓝 infty := (isOpen_N α).mem_nhds (Or.inl rfl)

theorem exists_N_subset {U : Set AlteredLongRay} (hU : U ∈ 𝓝 infty) : ∃ α, N α ⊆ U := by
  obtain ⟨V, hV, hVo, h⟩ := mem_nhds_iff.1 hU
  obtain ⟨α, hα⟩ := (isOpen_iff.1 hVo).2 h
  refine ⟨α, ?_⟩
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  exacts [hV h, hV (hα x hx)]

theorem isOpen_image {V : Set LongRay} (hV : IsOpen V) : IsOpen (ofRay '' V) := by
  refine isOpen_iff.2 ⟨by rwa [preimage_image_eq _ ofRay_injective], ?_⟩
  rintro ⟨x, -, h⟩; exact absurd h (ofRay_ne_infty x)

theorem isOpenEmbedding : Topology.IsOpenEmbedding ofRay :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.2 fun _ hU => (isOpen_iff.1 hU).1) ofRay_injective fun _ => isOpen_image

theorem continuous_ofRay : Continuous ofRay := isOpenEmbedding.continuous

theorem tail_unbounded (α : W) (c : LongRay) : ∃ x ∈ tail α, c < x := by
  obtain ⟨d, hd⟩ := exists_gt (max c (LongRay.mk α z))
  obtain ⟨w, h1, -, h3⟩ := exists_tail_between hd
  exact ⟨w, ⟨(fst_le (le_max_right c (LongRay.mk α z))).trans h3.1, h3.2⟩,
    (le_max_left _ _).trans_lt h1⟩

theorem denseRange : DenseRange ofRay := by
  intro y
  rcases cases' y with rfl | ⟨x, rfl⟩
  · refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨α, hα⟩ := exists_N_subset hU
    obtain ⟨x, hx, -⟩ := tail_unbounded α ⊥
    exact ⟨_, hα (ofRay_mem_N.2 hx), x, rfl⟩
  · exact subset_closure ⟨x, rfl⟩

instance : T2Space AlteredLongRay := by
  have key : ∀ x : LongRay, ∃ u v : Set AlteredLongRay, IsOpen u ∧ IsOpen v ∧
      infty ∈ u ∧ ofRay x ∈ v ∧ Disjoint u v := by
    intro x
    refine ⟨N (next x).1, ofRay '' Iio (next x), isOpen_N _, isOpen_image isOpen_Iio,
      Or.inl rfl, ⟨x, lt_next x, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ h ⟨y, hy, rfl⟩
    have h1 := (ofRay_mem_N.1 h).1
    have h2 : next x ≤ y := by
      rcases eq_or_lt_of_le h1 with h | h
      · exact mk_le_mk.2 (Or.inr ⟨h, y.2.2.1⟩)
      · exact mk_le_mk.2 (Or.inl h)
    exact absurd hy (not_lt.2 h2)
  refine ⟨fun a b hab => ?_⟩
  rcases cases' a with rfl | ⟨x, rfl⟩ <;> rcases cases' b with rfl | ⟨y, rfl⟩
  · exact absurd rfl hab
  · exact key y
  · obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := key x
    exact ⟨v, u, hv, hu, h2, h1, h3.symm⟩
  · obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := t2_separation (fun h => hab (congrArg ofRay h) : x ≠ y)
    exact ⟨_, _, isOpen_image hu, isOpen_image hv, mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      (disjoint_image_iff ofRay_injective).2 h3⟩

theorem isClosed_image_of_isCompact {K : Set LongRay} (hK : IsCompact K) :
    IsClosed (ofRay '' K) := (hK.image continuous_ofRay).isClosed

/-! ### The properties -/

theorem not_semiregular : ¬ Semiregular AlteredLongRay := by
  intro h
  obtain ⟨O, ⟨hO, hreg⟩, hinf, hON⟩ := h.mem_nhds_iff.1 (N_mem_nhds (⊥ : LongRay).1)
  obtain ⟨α, hα⟩ := exists_N_subset (hO.mem_nhds hinf)
  have h1 : ofRay '' Ioi (LongRay.mk α z) ⊆ closure O := by
    rintro _ ⟨y, hy, rfl⟩
    refine closure_mono hα (mem_closure_iff_nhds.2 fun U hU => ?_)
    have hU' : ofRay ⁻¹' U ∈ 𝓝 y := continuous_ofRay.continuousAt.preimage_mem_nhds hU
    obtain ⟨d, hd, hd'⟩ := exists_Ico_subset_of_mem_nhds hU' (LongRay.exists_gt y)
    obtain ⟨w, h2, h3, h4⟩ := exists_tail_between hd
    exact ⟨ofRay w, hd' ⟨h2.le, h3⟩, ofRay_mem_N.2 ⟨(fst_le (le_of_lt hy)).trans h4.1, h4.2⟩⟩
  have h2 : ofRay (next (LongRay.mk α z)) ∈ O := by
    rw [← hreg]
    exact interior_maximal h1 (isOpen_image isOpen_Ioi) ⟨_, lt_next _, rfl⟩
  exact not_mem_ordPts.2 (ofRay_mem_N.1 (hON h2)).2 (next_mem_ordPts _)

theorem not_hasCountablePiCharacter : ¬ HasCountablePiCharacter AlteredLongRay := by
  intro h
  obtain ⟨V, hV, hV'⟩ := h infty
  have h1 : ∀ n, ∃ x, ofRay x ∈ V n := by
    intro n
    obtain ⟨_, hy, x, rfl⟩ := denseRange.inter_open_nonempty (V n) (hV n).1 (hV n).2
    exact ⟨x, hy⟩
  choose v hv using h1
  obtain ⟨c, hc⟩ := exists_gt_seq v
  obtain ⟨n, hn⟩ := hV' _ (N_mem_nhds (next c).1)
  have h2 := (ofRay_mem_N.1 (hn (hv n))).1
  exact absurd (fst_le (hc n).le) (not_le.2 (lt_of_lt_of_le (Order.lt_succ c.1) h2))

theorem wellBased : WellBased AlteredLongRay := by
  intro y
  rcases cases' y with rfl | ⟨x, rfl⟩
  · refine ⟨range N, ?_, fun U hU => ?_, ?_⟩
    · rintro _ ⟨α, rfl⟩; exact N_mem_nhds α
    · obtain ⟨α, hα⟩ := exists_N_subset hU
      exact ⟨_, ⟨α, rfl⟩, hα⟩
    · have hanti : ∀ α β, α ≤ β → N β ⊆ N α := fun α β h =>
        insert_subset_insert (image_mono fun x hx => ⟨h.trans hx.1, hx.2⟩)
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ -
      rcases le_total α β with h | h
      exacts [Or.inr (hanti _ _ h), Or.inl (hanti _ _ h)]
  · obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
    refine ⟨range fun n => ofRay '' B n, ?_, fun U hU => ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact isOpenEmbedding.isOpenMap.image_mem_nhds (hB.1.mem_of_mem trivial)
    · obtain ⟨n, -, hn⟩ := hB.1.mem_iff.1 (continuous_ofRay.continuousAt.preimage_mem_nhds hU)
      exact ⟨_, ⟨n, rfl⟩, image_subset_iff.2 hn⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ -
      rcases le_total m n with h | h
      exacts [Or.inr (image_mono (hB.2 h)), Or.inl (image_mono (hB.2 h))]

/-- A compact subset of the altered long ray meets the long ray in a compact set. -/
theorem isCompact_preimage {K : Set AlteredLongRay} (hK : IsCompact K) :
    IsCompact (ofRay ⁻¹' K) := by
  have hcl : IsClosed (ofRay ⁻¹' K) := hK.isClosed.preimage continuous_ofRay
  -- the ordinal points of `K` are bounded
  have h1 : IsCompact (ofRay ⁻¹' K ∩ ordPts) := by
    have h2 : IsCompact (K ∩ (N (⊥ : LongRay).1)ᶜ) := hK.inter_right (isOpen_N _).isClosed_compl
    have h3 : ofRay '' (ofRay ⁻¹' K ∩ ordPts) = K ∩ (N (⊥ : LongRay).1)ᶜ := by
      ext y; constructor
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨hx, fun h => not_mem_ordPts.2 (ofRay_mem_N.1 h).2 hx'⟩
      · rintro ⟨hy, hy'⟩
        rcases cases' y with rfl | ⟨x, rfl⟩
        · exact absurd (Or.inl rfl) hy'
        · refine ⟨x, ⟨hy, ?_⟩, rfl⟩
          by_contra h
          exact hy' (ofRay_mem_N.2 ⟨fst_le bot_le, not_mem_ordPts.1 h⟩)
    rw [isOpenEmbedding.isEmbedding.isCompact_iff, h3]; exact h2
  obtain ⟨c, hc⟩ := exists_bound h1
  suffices h : ∃ d, ∀ x ∈ ofRay ⁻¹' K, x ≤ d by
    obtain ⟨d, hd⟩ := h
    exact (isCompact_Iic d).of_isClosed_subset hcl hd
  by_contra! hub
  choose y hy hy' using hub
  obtain ⟨u, m, h0, -, hv⟩ := exists_closing (fun x => next (y x))
    (fun x => (hy' x).le.trans (lt_next _).le) c
  have h2 := hv y fun x => ⟨(hy' x).le, (lt_next _).le⟩
  have h3 := hv (fun x => next (y x)) fun x => ⟨(hy' x).le.trans (lt_next _).le, le_rfl⟩
  have hm1 : m ∈ ofRay ⁻¹' K := hcl.mem_of_tendsto h2.1 (Eventually.of_forall fun n => hy _)
  have hm2 : m ∈ ordPts :=
    isClosed_ordPts.mem_of_tendsto h3.1 (Eventually.of_forall fun n => next_mem_ordPts _)
  refine absurd (hc m ⟨hm1, hm2⟩) (not_le.2 ?_)
  calc c < y c := hy' c
    _ = y (u 0) := by rw [h0]
    _ ≤ m := h2.2 0

theorem isClosed_inter_range {K : Set AlteredLongRay} (hK : IsCompact K) :
    IsClosed (K ∩ range ofRay) := by
  rw [← image_preimage_eq_inter_range]
  exact isClosed_image_of_isCompact (isCompact_preimage hK)

theorem not_isClosed_range : ¬ IsClosed (range ofRay) := by
  intro h
  have : infty ∈ range ofRay := by rw [h.closure_eq.symm]; exact denseRange _
  obtain ⟨x, hx⟩ := this
  exact ofRay_ne_infty x hx

theorem not_kOneSpace : ¬ KOneSpace AlteredLongRay := by
  intro h
  refine not_isClosed_range (h _ fun K hK => ?_)
  have := (isClosed_inter_range hK).preimage (continuous_subtype_val (p := fun x => x ∈ K))
  convert this using 1
  ext x; simp

theorem not_kThreeSpace : ¬ KThreeSpace AlteredLongRay := by
  intro h
  refine not_isClosed_range (h _ fun K hK _ => ?_)
  have := (isClosed_inter_range hK).preimage (continuous_subtype_val (p := fun x => x ∈ K))
  convert this using 1
  ext x; simp

theorem not_kTwoSpace : ¬ KTwoSpace AlteredLongRay := by
  intro h
  refine not_isClosed_range (h _ fun K _ _ _ f => ?_)
  have := (isClosed_inter_range (isCompact_range f.continuous)).preimage f.continuous
  convert this using 1
  ext x; simp

theorem not_cgwh : ¬ CGWH AlteredLongRay := fun h => not_kTwoSpace h.1

theorem not_stronglyKC : ¬ StronglyKC AlteredLongRay := by
  intro h
  refine not_isClosed_range (h _ (IsSeqCompact.isCountablyCompact ?_))
  intro u hu
  choose v hv using hu
  obtain ⟨a, -, φ, hφ, ha⟩ := isSeqCompact_univ (X := LongRay) (x := v) (fun _ => trivial)
  exact ⟨ofRay a, ⟨a, rfl⟩, φ, hφ,
    ((continuous_ofRay.tendsto a).comp ha).congr fun n => hv _⟩

theorem fixedPointProperty : FixedPointProperty AlteredLongRay := by
  intro f
  let g : LongRay → AlteredLongRay := fun x => f (ofRay x)
  have hg : Continuous g := f.continuous.comp continuous_ofRay
  have hclosed : IsClosed (g ⁻¹' range ofRay) := by
    refine IsSeqClosed.isClosed fun u x hu hx => ?_
    choose v hv using hu
    obtain ⟨c, hc⟩ := exists_gt_seq v
    have h1 : g x ∈ ofRay '' Iic c :=
      (isClosed_image_of_isCompact (isCompact_Iic c)).mem_of_tendsto ((hg.tendsto x).comp hx)
        (Eventually.of_forall fun n => ⟨v n, (hc n).le, hv n⟩)
    exact image_subset_range _ _ h1
  have hopen : IsOpen (g ⁻¹' range ofRay) := isOpenEmbedding.isOpen_range.preimage hg
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · -- everything goes to `∞`
    have h1 : ∀ x, g x = infty := fun x =>
      (cases' (g x)).resolve_right fun ⟨y, hy⟩ => by
        have : x ∈ g ⁻¹' range ofRay := ⟨y, hy.symm⟩
        rw [h] at this; exact this
    refine ⟨infty, ?_⟩
    have h2 : (f : AlteredLongRay → AlteredLongRay) = fun _ => infty :=
      denseRange.equalizer f.continuous continuous_const (funext h1)
    rw [h2]
  · have h1 : ∀ x, ∃ y, ofRay y = g x := fun x => by
      have : x ∈ g ⁻¹' range ofRay := h ▸ mem_univ x
      exact this
    choose k hk using h1
    have hkc : Continuous k := by
      rw [isOpenEmbedding.isInducing.continuous_iff]
      exact hg.congr fun x => (hk x).symm
    obtain ⟨y, hy⟩ := exists_fixed k hkc
    exact ⟨ofRay y, by change g y = _; rw [← hk, hy]⟩

theorem sigmaConnected : SigmaConnected AlteredLongRay := by
  intro ι _ F hF hdis hcov
  let J := {i : ι // (ofRay ⁻¹' F i).Nonempty}
  have hJ : Subsingleton J := by
    refine LongRay.sigmaConnected J (fun j => ofRay ⁻¹' F j.1)
      (fun j => ⟨(hF j.1).1.preimage continuous_ofRay, j.2⟩)
      (fun i j hij => Disjoint.preimage _ (hdis fun h => hij (Subtype.ext h))) ?_
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ (ofRay x))
    exact mem_iUnion.2 ⟨⟨i, x, hi⟩, hi⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov ▸ mem_univ (ofRay ⊥))
  let j₀ : J := ⟨i₀, ⊥, hi₀⟩
  have h1 : F i₀ = univ := by
    refine (hF i₀).1.closure_eq.symm.trans (Dense.closure_eq (denseRange.mono ?_))
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ (ofRay x))
    have : (⟨i, x, hi⟩ : J) = j₀ := Subsingleton.elim _ _
    rw [← show i = i₀ from congrArg Subtype.val this]; exact hi
  have h2 : ∀ i, i = i₀ := by
    intro i
    by_contra h
    obtain ⟨x, hx⟩ := (hF i).2
    exact disjoint_left.1 (hdis h) hx (h1 ▸ mem_univ x)
  exact ⟨fun i j => (h2 i).trans (h2 j).symm⟩

/-- The open cover used against submetacompactness and subparacompactness. -/
noncomputable def cover : Set (Set AlteredLongRay) :=
  insert (N (⊥ : LongRay).1) (range fun c : LongRay => ofRay '' Iio c)

theorem isOpenCover_cover : IsOpenCover' AlteredLongRay cover := by
  constructor
  · rintro _ (rfl | ⟨c, rfl⟩)
    exacts [isOpen_N _, isOpen_image isOpen_Iio]
  · refine eq_univ_of_forall fun y => ?_
    rcases cases' y with rfl | ⟨x, rfl⟩
    · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨c, hc⟩ := LongRay.exists_gt x
      exact ⟨_, Or.inr ⟨c, rfl⟩, x, hc, rfl⟩

/-- A subset of a member of the cover that contains an ordinal point is bounded. -/
theorem exists_bound_of_subset {V : Set AlteredLongRay} (hV : ∃ U ∈ cover, V ⊆ U) {y : LongRay}
    (hy : y ∈ ordPts) (hyV : ofRay y ∈ V) : ∃ c, ∀ x, ofRay x ∈ V → x < c := by
  obtain ⟨U, rfl | ⟨c, rfl⟩, hVU⟩ := hV
  · exact absurd hy (not_mem_ordPts.2 (ofRay_mem_N.1 (hVU hyV)).2)
  · refine ⟨c, fun x hx => ?_⟩
    obtain ⟨x', hx', h⟩ := hVU hx
    rw [← ofRay_injective h]; exact hx'

/-- If countably many sets cover the ordinal points, one of them is unbounded. -/
theorem exists_unbounded {S : ℕ → Set LongRay} (h : ∀ y ∈ ordPts, ∃ n, y ∈ S n) :
    ∃ n, ∀ a, ∃ y ∈ S n, a < y := by
  by_contra! hcon
  choose b hb using hcon
  obtain ⟨c, hc⟩ := exists_gt_seq b
  obtain ⟨y, hy, hcy⟩ := exists_ordPt_gt c
  obtain ⟨n, hn⟩ := h y hy
  exact absurd (hb n y hn) (not_le.2 ((hc n).trans hcy))

theorem not_submetacompact : ¬ Submetacompact AlteredLongRay := by
  intro h
  obtain ⟨𝒱, h1, h2⟩ := h cover isOpenCover_cover
  let S : ℕ → Set LongRay := fun n => {y | y ∈ ordPts ∧ {V ∈ 𝒱 n | ofRay y ∈ V}.Finite}
  obtain ⟨n, hn⟩ := exists_unbounded (S := S) fun y hy => by
    obtain ⟨n, hn⟩ := h2 (ofRay y); exact ⟨n, hy, hn⟩
  -- a common bound for the finitely many members through `y`
  have hB : ∀ y, ∃ c, y ∈ S n → ∀ V ∈ 𝒱 n, ofRay y ∈ V → ∀ x, ofRay x ∈ V → x < c := by
    intro y
    by_cases hy : y ∈ S n
    · have h3 : ∀ V, ∃ c, V ∈ 𝒱 n → ofRay y ∈ V → ∀ x, ofRay x ∈ V → x < c := by
        intro V
        by_cases hV : V ∈ 𝒱 n ∧ ofRay y ∈ V
        · obtain ⟨c, hc⟩ := exists_bound_of_subset ((h1 n).2 V hV.1) hy.1 hV.2
          exact ⟨c, fun _ _ => hc⟩
        · exact ⟨⊥, fun h h' => absurd ⟨h, h'⟩ hV⟩
      choose c hc using h3
      obtain ⟨d, hd⟩ := exists_gt_of_countable (hy.2.image c).countable
      exact ⟨d, fun _ V hV hyV x hx =>
        (hc V hV hyV x hx).trans (hd _ (mem_image_of_mem c ⟨hV, hyV⟩))⟩
    · exact ⟨⊥, fun h => absurd h hy⟩
  choose B hB using hB
  obtain ⟨v, m, -, hv, hvB, hm⟩ := exists_run (S := S n) (fun y hy => hy.1) hn B
  obtain ⟨V, hV, hmV⟩ : ofRay m ∈ ⋃₀ 𝒱 n := (h1 n).1.2 ▸ mem_univ _
  have h3 : ∀ᶠ k in atTop, ofRay (v k) ∈ V :=
    ((continuous_ofRay.tendsto m).comp hm).eventually (((h1 n).1.1 V hV).mem_nhds hmV)
  obtain ⟨k, hk⟩ := eventually_atTop.1 h3
  have h4 := hB (v k) (hv k) V hV (hk k le_rfl) (v (k + 1)) (hk _ (Nat.le_succ k))
  exact lt_asymm h4 (hvB k)

theorem not_subparacompact : ¬ Subparacompact AlteredLongRay := by
  intro h
  obtain ⟨𝒟, h1, h2, h3⟩ := h cover isOpenCover_cover
  let S : ℕ → Set LongRay := fun n => {y | y ∈ ordPts ∧ ofRay y ∈ ⋃₀ 𝒟 n}
  obtain ⟨n, hn⟩ := exists_unbounded (S := S) fun y hy => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (h2 ▸ mem_univ (ofRay y)); exact ⟨n, hy, hn⟩
  have hB : ∀ y, ∃ c D, y ∈ S n → D ∈ 𝒟 n ∧ ofRay y ∈ D ∧ ∀ x, ofRay x ∈ D → x < c := by
    intro y
    by_cases hy : y ∈ S n
    · obtain ⟨hy1, D, hD, hyD⟩ := hy
      obtain ⟨c, hc⟩ := exists_bound_of_subset (h1 n D hD).2 hy1 hyD
      exact ⟨c, D, fun _ => ⟨hD, hyD, hc⟩⟩
    · exact ⟨⊥, ∅, fun h => absurd h hy⟩
  choose B D hBD using hB
  obtain ⟨v, m, -, hv, hvB, hm⟩ := exists_run (S := S n) (fun y hy => hy.1) hn B
  obtain ⟨M, hM, hsub⟩ := h3 n (ofRay m)
  have h4 : ∀ᶠ k in atTop, ofRay (v k) ∈ M :=
    ((continuous_ofRay.tendsto m).comp hm).eventually hM
  obtain ⟨k, hk⟩ := eventually_atTop.1 h4
  obtain ⟨h5, h6, h7⟩ := hBD (v k) (hv k)
  obtain ⟨h8, h9, -⟩ := hBD (v (k + 1)) (hv (k + 1))
  have h10 : D (v k) = D (v (k + 1)) :=
    hsub ⟨h5, _, h6, hk k le_rfl⟩ ⟨h8, _, h9, hk _ (Nat.le_succ k)⟩
  exact lt_asymm (h7 _ (h10 ▸ h9)) (hvB k)

theorem baireSpace : BaireSpace AlteredLongRay := by
  refine ⟨fun f hfo hfd => ?_⟩
  have h1 : Dense (⋂ n, ofRay ⁻¹' f n) :=
    dense_iInter_of_isOpen_nat (fun n => (hfo n).preimage continuous_ofRay)
      fun n => (hfd n).preimage isOpenEmbedding.isOpenMap
  refine (denseRange.dense_image continuous_ofRay h1).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iInter.2 fun n => mem_iInter.1 hx n

theorem stronglyChoquet : StronglyChoquet AlteredLongRay := by
  classical
  -- the answer to a move at a point of the long ray
  have h1 : ∀ p : AlteredLongRay × Set AlteredLongRay, ∃ V : Set AlteredLongRay,
      IsOpen p.2 → p.1 ∈ p.2 → IsOpen V ∧ p.1 ∈ V ∧ V ⊆ p.2 ∧
        (p.1 ≠ infty → IsCompact (closure V) ∧ closure V ⊆ p.2 ∧ V ⊆ range ofRay) := by
    rintro ⟨x, U⟩
    by_cases h : IsOpen U ∧ x ∈ U
    · rcases cases' x with rfl | ⟨a, rfl⟩
      · exact ⟨U, fun hU hx => ⟨hU, hx, Subset.rfl, fun h => absurd rfl h⟩⟩
      · obtain ⟨K, hK, haK, hKU⟩ := exists_compact_subset (h.1.preimage continuous_ofRay) h.2
        have hcl : closure (ofRay '' interior K) ⊆ ofRay '' K :=
          closure_minimal (image_mono interior_subset) (isClosed_image_of_isCompact hK)
        have hKU' : ofRay '' K ⊆ U := image_subset_iff.2 hKU
        exact ⟨ofRay '' interior K, fun _ _ => ⟨isOpen_image isOpen_interior,
          mem_image_of_mem _ haK, (image_mono interior_subset).trans hKU', fun _ =>
          ⟨(hK.image continuous_ofRay).of_isClosed_subset isClosed_closure hcl,
            hcl.trans hKU', image_subset_range _ _⟩⟩⟩
    · exact ⟨∅, fun h2 h3 => absurd ⟨h2, h3⟩ h⟩
  choose τ hτ using h1
  refine ⟨fun l => match l.getLast? with
    | some p => τ p
    | none => univ, fun x U hU => ?_⟩
  intro V
  have hV : ∀ n, V n = τ (x n, U n) := by
    intro n
    simp only [V, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.getLast?_append, List.getLast?_singleton, Option.some_or]
  have hτ' := fun n => hτ (x n, U n) (hU n).1 (hU n).2
  refine ⟨fun n _ => by rw [hV]; exact ⟨(hτ' n).1, (hτ' n).2.1, (hτ' n).2.2.1⟩, fun hleg => ?_⟩
  have hanti : Antitone U := antitone_nat_of_succ_le fun n =>
    (hleg n).trans (by rw [hV]; exact (hτ' n).2.2.1)
  by_cases h : ∀ n, x n = infty
  · exact ⟨infty, mem_iInter.2 fun n => h n ▸ (hU n).2⟩
  push Not at h
  obtain ⟨n, hn⟩ := h
  have hrange : ∀ k, n ≤ k → x k ≠ infty := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact hn
    · have h2 : x k ∈ V n := hleg n (hanti (Nat.succ_le_of_lt hk) (hU k).2)
      rw [hV] at h2
      obtain ⟨a, ha⟩ := ((hτ' n).2.2.2 hn).2.2 h2
      rw [← ha]; exact ofRay_ne_infty a
  have hc := fun k => (hτ' (n + k)).2.2.2 (hrange (n + k) (Nat.le_add_right _ _))
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => closure (V (n + k)))
    (fun k => by
      have h3 : V (n + (k + 1)) ⊆ V (n + k) := by
        rw [hV (n + (k + 1))]
        exact (hτ' (n + (k + 1))).2.2.1.trans (hleg (n + k))
      exact closure_mono h3)
    (fun k => ⟨x (n + k), subset_closure (by rw [hV]; exact (hτ' (n + k)).2.1)⟩)
    (by rw [hV]; exact (hc 0).1) (fun k => isClosed_closure)
  refine ⟨y, mem_iInter.2 fun k => ?_⟩
  have h4 : y ∈ closure (V (n + k)) := mem_iInter.1 hy k
  rw [hV] at h4
  exact hanti (Nat.le_add_left k n) ((hc k).2.1 h4)

theorem cozeroComplemented : CozeroComplemented AlteredLongRay := by
  intro f
  obtain ⟨a, c, hc⟩ := eventually_const (fun x => f (ofRay x)) (f.continuous.comp continuous_ofRay)
  have hfi : f infty = c := by
    have h1 : f infty ∈ closure {c} := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨α, hα⟩ := exists_N_subset (f.continuous.continuousAt.preimage_mem_nhds hU)
      obtain ⟨x, hx, hax⟩ := tail_unbounded α a
      exact ⟨c, by rw [← hc x hax.le]; exact hα (ofRay_mem_N.2 hx), rfl⟩
    simpa using h1
  obtain ⟨b, hab⟩ := LongRay.exists_gt a
  have hb : ⊥ < b := bot_le.trans_lt hab
  let φ := co b hb
  let S : Set ℝ := insert (-1) (φ '' {x | x ≤ b ∧ f (ofRay x) ≠ 0})
  have hSne : S.Nonempty := ⟨-1, Or.inl rfl⟩
  let g₀ : ℝ → ℝ := fun r => Metric.infDist r S
  have hg₀ : Continuous g₀ := Metric.continuous_infDist_pt S
  let g : AlteredLongRay → ℝ := fun y => Option.elim y (g₀ 1) fun x => g₀ (φ x)
  have hgr : ∀ x, g (ofRay x) = g₀ (φ x) := fun _ => rfl
  have hgi : g infty = g₀ 1 := rfl
  have hφc : Continuous φ := continuous_co b hb
  have hφb : ∀ x, b ≤ x → φ x = 1 := fun x hx => co_of_le b hb hx
  have hgc : Continuous g := by
    refine continuous_def.2 fun U hU => isOpen_iff.2 ⟨?_, fun h => ⟨(next b).1, fun x hx => ?_⟩⟩
    · exact hU.preimage (hg₀.comp hφc)
    · have h1 : b ≤ x := by
        by_contra! h'
        exact absurd (fst_le h'.le) (not_le.2 (lt_of_lt_of_le (Order.lt_succ b.1) hx.1))
      change g₀ (φ x) ∈ U
      rw [hφb x h1]; exact h
  -- `g` vanishes where `f` does not
  have hzero : ∀ x, f (ofRay x) ≠ 0 → g₀ (φ x) = 0 := by
    intro x hx
    refine Metric.infDist_zero_of_mem (Or.inr ?_)
    rcases le_total x b with h | h
    · exact ⟨x, ⟨h, hx⟩, rfl⟩
    · refine ⟨b, ⟨le_rfl, ?_⟩, by rw [hφb x h, hφb b le_rfl]⟩
      rw [hc b hab.le, ← hc x (hab.le.trans h)]; exact hx
  -- `g` does not vanish where `f` vanishes locally
  have hpos : ∀ x, x ≤ b → {y | f (ofRay y) = 0} ∈ 𝓝 x → g₀ (φ x) ≠ 0 := by
    intro x hxb hx h0
    have h1 : φ x ∈ closure S := (Metric.mem_closure_iff_infDist_zero hSne).2 h0
    rw [show S = insert (-1) _ from rfl, insert_eq, closure_union, closure_singleton] at h1
    have h01 := co_mem b hb x
    rcases h1 with h1 | h1
    · have : (0 : ℝ) ≤ -1 := h1 ▸ h01.1
      norm_num at this
    · obtain ⟨s, hs, hs'⟩ := mem_closure_iff_seq_limit.1 h1
      choose y hy hys using hs
      have h2 : Tendsto (fun n => un b hb (s n)) atTop (𝓝 (un b hb (φ x))) :=
        ((continuous_un b hb).tendsto _).comp hs'
      rw [show un b hb (φ x) = x from un_co b hb hxb] at h2
      have h3 : ∀ n, un b hb (s n) = y n := fun n => by
        rw [← hys n]; exact un_co b hb (hy n).1
      obtain ⟨n, hn⟩ := (h2.eventually hx).exists
      rw [h3] at hn
      exact (hy n).2 hn
  refine ⟨⟨g, hgc⟩, disjoint_left.2 fun y hy hy' => ?_, ?_⟩
  · rcases cases' y with rfl | ⟨x, rfl⟩
    · refine hy' ?_
      change g₀ 1 = 0
      rw [← hφb b le_rfl]
      refine hzero b ?_
      rw [hc b hab.le, ← hfi]; exact hy
    · exact hy' (hzero x hy)
  · refine dense_iff_inter_open.2 fun U hU hne => ?_
    by_contra hcon
    have hf0 : ∀ y ∈ U, f y = 0 := fun y hy => by
      by_contra h; exact hcon ⟨y, hy, Or.inl h⟩
    have hg0 : ∀ y ∈ U, g y = 0 := fun y hy => by
      by_contra h; exact hcon ⟨y, hy, Or.inr h⟩
    obtain ⟨_, hxU, x, rfl⟩ := denseRange.inter_open_nonempty U hU hne
    have hnhds : {y | f (ofRay y) = 0} ∈ 𝓝 x :=
      mem_of_superset ((hU.preimage continuous_ofRay).mem_nhds hxU) fun y hy => hf0 _ hy
    rcases le_total x b with h | h
    · exact hpos x h hnhds (hg0 _ hxU)
    · have hc0 : c = 0 := by rw [← hc x (hab.le.trans h)]; exact hf0 _ hxU
      have h1 : {y | f (ofRay y) = 0} ∈ 𝓝 b :=
        mem_of_superset (Ioi_mem_nhds hab) fun y hy => by
          change f (ofRay y) = 0
          rw [hc y (le_of_lt hy), hc0]
      refine hpos b le_rfl h1 ?_
      rw [hφb b le_rfl, ← hφb x h]; exact hg0 _ hxU

end AlteredLongRay
