/-
Coordinates on initial intervals as total functions, and null-homotopies in the long ray,
the open long ray and the long line.
-/
import LongRay.Instability

open Set Filter Topology unitInterval

namespace LongRay

section Chart

variable (b : LongRay) (hb : ⊥ < b)

/-- The coordinate `[0,b] ≃ [0,1]`, extended by `1` above `b`. -/
noncomputable def co (y : LongRay) : ℝ := (iso b hb ⟨min y b, bot_le, min_le_right _ _⟩ : I)

/-- The inverse coordinate, extended to all reals. -/
noncomputable def un (r : ℝ) : LongRay := ((iso b hb).symm (projIcc 0 1 zero_le_one r)).1

theorem continuous_co : Continuous (co b hb) :=
  continuous_subtype_val.comp ((iso b hb).continuous.comp (by fun_prop))

theorem continuous_un : Continuous (un b hb) :=
  continuous_subtype_val.comp ((iso b hb).symm.continuous.comp continuous_projIcc)

theorem co_mem (y : LongRay) : co b hb y ∈ Icc (0 : ℝ) 1 := (iso b hb _).2

theorem co_monotone : Monotone (co b hb) := fun x y h =>
  (iso b hb).monotone (show min x b ≤ min y b from min_le_min_right _ h)

theorem co_strictMonoOn : StrictMonoOn (co b hb) (Iic b) := fun x hx y hy h =>
  (iso b hb).strictMono (show min x b < min y b by rwa [min_eq_left hx, min_eq_left hy])

theorem un_co {y : LongRay} (hy : y ≤ b) : un b hb (co b hb y) = y := by
  simp only [un, co, projIcc_val, OrderIso.symm_apply_apply]
  exact min_eq_left hy

theorem un_le (r : ℝ) : un b hb r ≤ b := ((iso b hb).symm _).2.2

theorem co_un {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : co b hb (un b hb r) = r := by
  have h : (⟨min (un b hb r) b, bot_le, min_le_right _ _⟩ : Icc ⊥ b) =
      (iso b hb).symm (projIcc 0 1 zero_le_one r) := Subtype.ext (min_eq_left (un_le b hb r))
  simp only [co, h, OrderIso.apply_symm_apply, projIcc_of_mem _ hr]

theorem un_strictMonoOn : StrictMonoOn (un b hb) (Icc 0 1) := fun r hr s hs h => by
  by_contra! h'
  have := co_monotone b hb h'
  rw [co_un b hb hr, co_un b hb hs] at this
  exact absurd h (not_lt.2 this)

theorem co_bot : co b hb ⊥ = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, co b hb y = 0 := ⟨un b hb 0, co_un b hb ⟨le_rfl, zero_le_one⟩⟩
  exact le_antisymm (hy ▸ co_monotone b hb bot_le) (co_mem b hb _).1

theorem co_self : co b hb b = 1 := by
  have h1 : co b hb (un b hb 1) = 1 := co_un b hb ⟨zero_le_one, le_rfl⟩
  exact le_antisymm (co_mem b hb _).2 (h1 ▸ co_monotone b hb (un_le b hb 1))

theorem co_of_le {y : LongRay} (h : b ≤ y) : co b hb y = 1 :=
  le_antisymm (co_mem b hb _).2 (co_self b hb ▸ co_monotone b hb h)

theorem un_zero : un b hb 0 = ⊥ := by rw [← co_bot b hb]; exact un_co b hb bot_le

theorem un_one : un b hb 1 = b := by
  have := un_co b hb (le_refl b); rwa [co_self] at this

theorem co_pos {y : LongRay} (h : ⊥ < y) : 0 < co b hb y := by
  rcases le_total y b with h' | h'
  · have := co_strictMonoOn b hb (mem_Iic.2 bot_le) h' h
    rwa [co_bot] at this
  · rw [co_of_le b hb h']; exact one_pos

theorem bot_lt_un {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : ⊥ < un b hb r := by
  have := un_strictMonoOn b hb ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1⟩ h0
  rwa [un_zero] at this

end Chart

/-! ### Null-homotopies -/

/-- Convex combinations stay in `[0,1]`. -/
theorem convex_mem {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (t : I) :
    (1 - (t : ℝ)) * r + t * s ∈ Icc (0 : ℝ) 1 := by
  have h0 := t.2.1; have h1 := t.2.2
  constructor
  · have := mul_nonneg (sub_nonneg.2 h1) hr.1
    have := mul_nonneg h0 hs.1
    linarith
  · have := mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 h1)
    have := mul_le_mul_of_nonneg_left hs.2 h0
    linarith

theorem nullhomotopic {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, LongRay)) :
    f.Nullhomotopic := by
  obtain ⟨c, hc⟩ := exists_bound_map f
  obtain ⟨b, hb'⟩ := exists_gt c
  have hb : ⊥ < b := bot_le.trans_lt hb'
  refine ⟨b, ⟨{ toFun := fun x => un b hb ((1 - (x.1 : ℝ)) * co b hb (f x.2) + x.1 * 1)
                continuous_toFun := ?_
                map_zero_left := fun x => ?_
                map_one_left := fun x => ?_ }⟩⟩
  · have := continuous_co b hb
    exact (continuous_un b hb).comp (by fun_prop)
  · simpa using un_co b hb ((hc x).trans hb'.le)
  · simpa using un_one b hb

theorem nullhomotopic_open {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, OpenLongRay)) : f.Nullhomotopic := by
  obtain ⟨c, hc⟩ := exists_bound_map (⟨fun x => (f x).1, by fun_prop⟩ : C(K, LongRay))
  obtain ⟨b, hb'⟩ := exists_gt c
  have hb : ⊥ < b := bot_le.trans_lt hb'
  have hle : ∀ x, (f x).1 ≤ b := fun x => (hc x).trans hb'.le
  have hpos : ∀ x, 0 < co b hb (f x).1 := fun x => co_pos b hb (f x).2
  have hval : ∀ x : I × K, ⊥ < un b hb ((1 - (x.1 : ℝ)) * co b hb (f x.2).1 + x.1 * 1) := by
    intro x
    refine bot_lt_un b hb ?_ (convex_mem (co_mem b hb _) ⟨zero_le_one, le_rfl⟩ x.1).2
    rcases eq_or_lt_of_le x.1.2.2 with h | h
    · rw [h]; norm_num
    · have := mul_pos (sub_pos.2 h) (hpos x.2)
      have := x.1.2.1
      linarith
  refine ⟨⟨b, hb⟩, ⟨{ toFun := fun x => ⟨_, hval x⟩
                      continuous_toFun := ?_
                      map_zero_left := fun x => ?_
                      map_one_left := fun x => ?_ }⟩⟩
  · have := continuous_co b hb
    exact Continuous.subtype_mk ((continuous_un b hb).comp (by fun_prop)) _
  · exact Subtype.ext (by simpa using un_co b hb (hle x))
  · exact Subtype.ext (by simpa using un_one b hb)

/-- Any two paths with the same endpoints are homotopic. -/
theorem path_homotopic {x y : LongRay} (p q : Path x y) : p.Homotopic q := by
  obtain ⟨c, hc⟩ := exists_bound_map p.toContinuousMap
  obtain ⟨d, hd⟩ := exists_bound_map q.toContinuousMap
  obtain ⟨b, hb'⟩ := exists_gt (max c d)
  have hb : ⊥ < b := bot_le.trans_lt hb'
  have hp : ∀ t, p t ≤ b := fun t => (hc t).trans ((le_max_left _ _).trans hb'.le)
  have hq : ∀ t, q t ≤ b := fun t => (hd t).trans ((le_max_right _ _).trans hb'.le)
  refine ⟨{ toFun := fun a =>
              un b hb ((1 - (a.1 : ℝ)) * co b hb (p a.2) + a.1 * co b hb (q a.2))
            continuous_toFun := ?_
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · have := continuous_co b hb
    exact (continuous_un b hb).comp (by fun_prop)
  · simpa using un_co b hb (hp t)
  · simpa using un_co b hb (hq t)
  · have h1 : p t = q t := by
      rcases ht with rfl | ht
      · simp
      · rw [mem_singleton_iff.1 ht]; simp
    have : (1 - (s : ℝ)) * co b hb (p t) + s * co b hb (p t) = co b hb (p t) := by ring
    simp only [ContinuousMap.coe_mk, ← h1, this]
    exact un_co b hb (hp t)

instance : PathConnectedSpace LongRay := by
  have key : ∀ x : LongRay, Joined ⊥ x := by
    intro x
    obtain ⟨b, hb'⟩ := exists_gt x
    have hb : ⊥ < b := bot_le.trans_lt hb'
    refine ⟨⟨⟨fun t => un b hb (t * co b hb x), (continuous_un b hb).comp (by fun_prop)⟩, ?_, ?_⟩⟩
    · simpa using un_zero b hb
    · simpa using un_co b hb hb'.le
  exact ⟨⟨⊥⟩, fun x y => (key x).symm.trans (key y)⟩

instance : SimplyConnectedSpace LongRay :=
  simply_connected_iff_paths_homotopic'.2 ⟨inferInstance, fun p q => path_homotopic p q⟩

/-! ### Spheres -/

instance (n : ℕ) : CompactSpace (UnitSphere n) := by
  refine isCompact_iff_compactSpace.1 (?_ : IsCompact {x : Fin (n + 1) → ℝ | ∑ i, x i ^ 2 = 1})
  refine (isCompact_univ_pi fun _ : Fin (n + 1) => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x hx i _
  have h1 : x i ^ 2 ≤ 1 := by
    rw [← show ∑ i, x i ^ 2 = 1 from hx]
    exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

theorem weaklyContractible : WeaklyContractible LongRay :=
  ⟨inferInstance, fun _ f => nullhomotopic f⟩

theorem weaklyContractible_open : WeaklyContractible OpenLongRay := by
  obtain ⟨c, hc⟩ := exists_gt (⊥ : LongRay)
  exact ⟨⟨⟨c, hc⟩⟩, fun _ f => nullhomotopic_open f⟩

end LongRay

/-! ### The two-sided long line -/

namespace LongLine

open LongRay

/-- Points on the left half. -/
def neg (u : OpenLongRay) : LongLine := toLex (Sum.inl (OrderDual.toDual u))

/-- Points on the right half. -/
def pos (v : LongRay) : LongLine := toLex (Sum.inr v)

theorem neg_lt_neg {u v : OpenLongRay} : neg u < neg v ↔ v < u := Sum.Lex.inl_lt_inl_iff

theorem pos_lt_pos {u v : LongRay} : pos u < pos v ↔ u < v := Sum.Lex.inr_lt_inr_iff

theorem neg_lt_pos (u : OpenLongRay) (v : LongRay) : neg u < pos v := Sum.Lex.inl_lt_inr _ _

theorem cases' (x : LongLine) : (∃ u, x = neg u) ∨ ∃ v, x = pos v := by
  rcases x with u | v
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inr ⟨v, rfl⟩

/-- Signed coordinate. -/
noncomputable def sco (b : LongRay) (hb : ⊥ < b) (x : LongLine) : ℝ :=
  Sum.elim (fun u : OpenLongRayᵒᵈ => - co b hb (OrderDual.ofDual u).1) (co b hb) (ofLex x)

theorem sco_neg (b : LongRay) (hb : ⊥ < b) (u : OpenLongRay) :
    sco b hb (neg u) = - co b hb u.1 := rfl

theorem sco_pos (b : LongRay) (hb : ⊥ < b) (v : LongRay) : sco b hb (pos v) = co b hb v := rfl

theorem orderIso_Icc (b : LongRay) (hb : ⊥ < b) :
    Nonempty (Icc (neg ⟨b, hb⟩) (pos b) ≃o Icc (-1 : ℝ) 1) := by
  have hneg : ∀ u : OpenLongRay, neg u ∈ Icc (neg ⟨b, hb⟩) (pos b) → u.1 ≤ b := by
    intro u hu
    by_contra! h
    exact absurd hu.1 (not_le.2 (neg_lt_neg.2 h))
  have hpos : ∀ v : LongRay, pos v ∈ Icc (neg ⟨b, hb⟩) (pos b) → v ≤ b := by
    intro v hv
    by_contra! h
    exact absurd hv.2 (not_le.2 (pos_lt_pos.2 h))
  have hcp : ∀ u : OpenLongRay, 0 < co b hb u.1 := fun u => co_pos b hb u.2
  have hmono : StrictMonoOn (sco b hb) (Icc (neg ⟨b, hb⟩) (pos b)) := by
    intro x hx y hy hxy
    rcases cases' x with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases cases' y with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [sco_neg, sco_neg, neg_lt_neg_iff]
      exact co_strictMonoOn b hb (hneg v hy) (hneg u hx) (neg_lt_neg.1 hxy)
    · rw [sco_neg, sco_pos]
      linarith [hcp u, (co_mem b hb v).1]
    · exact absurd hxy (not_lt.2 (neg_lt_pos v u).le)
    · rw [sco_pos, sco_pos]
      exact co_strictMonoOn b hb (hpos u hx) (hpos v hy) (pos_lt_pos.1 hxy)
  have himg : sco b hb '' Icc (neg ⟨b, hb⟩) (pos b) = Icc (-1 : ℝ) 1 := by
    ext r; constructor
    · rintro ⟨x, -, rfl⟩
      rcases cases' x with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have := co_mem b hb u.1
        rw [sco_neg]; exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · have := co_mem b hb u
        rw [sco_pos]; exact ⟨by linarith [this.1], this.2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 r with h | h
      · refine ⟨pos (un b hb r), ⟨(neg_lt_pos _ _).le, ?_⟩, ?_⟩
        · exact not_lt.1 fun h' => absurd (pos_lt_pos.1 h') (not_lt.2 (un_le b hb r))
        · rw [sco_pos, co_un b hb ⟨h, h2⟩]
      · have hr : -r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hb0 : ⊥ < un b hb (-r) := bot_lt_un b hb (by linarith) hr.2
        refine ⟨neg ⟨un b hb (-r), hb0⟩, ⟨?_, (neg_lt_pos _ _).le⟩, ?_⟩
        · exact not_lt.1 fun h' => absurd (neg_lt_neg.1 h')
            (not_lt.2 (show (⟨un b hb (-r), hb0⟩ : OpenLongRay) ≤ ⟨b, hb⟩ from un_le b hb _))
        · rw [sco_neg, co_un b hb hr, neg_neg]
  exact ⟨(hmono.orderIso _ _).trans (Set.orderIsoOfEq _ _ himg)⟩

theorem weaklyContractible : WeaklyContractible LongLine := by
  refine ⟨⟨pos ⊥⟩, fun n f => ?_⟩
  obtain ⟨c0, hc0⟩ := LongRay.exists_gt (⊥ : LongRay)
  have : Nonempty (UnitSphere n) := ⟨⟨fun i => if i = 0 then 1 else 0, by simp⟩⟩
  have hK := isCompact_range f.continuous
  obtain ⟨m, hm⟩ := hK.exists_isLeast (range_nonempty f)
  obtain ⟨M, hM⟩ := hK.exists_isGreatest (range_nonempty f)
  obtain ⟨d, hd, hmd⟩ : ∃ d : OpenLongRay, c0 ≤ d.1 ∧ neg d ≤ m := by
    rcases cases' m with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨⟨max c0 u.1, hc0.trans_le (le_max_left _ _)⟩, le_max_left _ _, ?_⟩
      exact not_lt.1 fun h => absurd (neg_lt_neg.1 h) (not_lt.2
        (show u ≤ ⟨max c0 u.1, _⟩ from Subtype.coe_le_coe.1 (le_max_right _ _)))
    · exact ⟨⟨c0, hc0⟩, le_rfl, (neg_lt_pos _ _).le⟩
  obtain ⟨d', hd'⟩ : ∃ d' : LongRay, M ≤ pos d' := by
    rcases cases' M with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨⊥, (neg_lt_pos _ _).le⟩
    · exact ⟨u, le_rfl⟩
  let b := max d.1 d'
  have hb : ⊥ < b := d.2.trans_le (le_max_left _ _)
  have h1 : neg ⟨b, hb⟩ ≤ neg d := not_lt.1 fun h => absurd (neg_lt_neg.1 h)
    (not_lt.2 (show d ≤ ⟨b, hb⟩ from Subtype.coe_le_coe.1 (le_max_left _ _)))
  have h2 : pos d' ≤ pos b := not_lt.1 fun h => absurd (pos_lt_pos.1 h)
    (not_lt.2 (le_max_right _ _))
  have hf : ∀ x, f x ∈ Icc (neg ⟨b, hb⟩) (pos b) := fun x =>
    ⟨h1.trans (hmd.trans (hm.2 (mem_range_self x))), (hM.2 (mem_range_self x)).trans (hd'.trans h2)⟩
  obtain ⟨e⟩ := orderIso_Icc b hb
  have : OrderTopology (Icc (neg ⟨b, hb⟩) (pos b)) := orderTopology_of_ordConnected
  have he := e.continuous
  have he' := e.symm.continuous
  have hsc : ∀ x : I × UnitSphere n, (1 - (x.1 : ℝ)) * (e ⟨f x.2, hf x.2⟩ : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    intro x
    have h0 := x.1.2.1; have h1 := x.1.2.2
    have h3 := (e ⟨f x.2, hf x.2⟩).2
    constructor <;> nlinarith [h3.1, h3.2]
  refine ⟨(e.symm ⟨0, by norm_num⟩).1,
    ⟨{ toFun := fun x => (e.symm ⟨_, hsc x⟩).1
       continuous_toFun := ?_
       map_zero_left := fun x => ?_
       map_one_left := fun x => ?_ }⟩⟩
  · refine continuous_subtype_val.comp (he'.comp (Continuous.subtype_mk ?_ _))
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp (he.comp ?_))
    exact Continuous.subtype_mk (by fun_prop) _
  · simp
  · simp

end LongLine
