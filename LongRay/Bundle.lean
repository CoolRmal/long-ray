/-
A locally trivial fiber bundle over the open long ray whose total space is contractible
(Problem 4.4 of Baillif, "Non-metrizable manifolds and contractibility"), and the
impossibility of such a bundle with compact fiber.
-/
import LongRay.Chart

open Set Filter Topology unitInterval

namespace LongRay

/-! ### The total space is contractible -/

theorem exists_risingPath (x : LongRay) (hx : ⊥ < x) :
    ∃ γ : C(I, LongRay), StrictMono γ ∧ γ 0 = ⊥ ∧ γ 1 = x :=
  ⟨⟨fun t => un x hx t, (continuous_un x hx).comp continuous_subtype_val⟩,
    fun s t h => un_strictMonoOn x hx s.2 t.2 h, un_zero x hx, un_one x hx⟩

instance : Nonempty RisingPath := by
  obtain ⟨c, hc⟩ := exists_gt (⊥ : LongRay)
  obtain ⟨γ, h1, h2, -⟩ := exists_risingPath c hc
  exact ⟨⟨γ, h1, h2⟩⟩

theorem contractible_risingPath : ContractibleSpace RisingPath := by
  obtain ⟨γ₀⟩ := (inferInstance : Nonempty RisingPath)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨γ₀, ⟨?_⟩⟩
  -- the homotopy as a function of three variables
  let h : (I × RisingPath) × I → LongRay := fun x =>
    max (x.1.2.1 (σ x.1.1 * x.2)) (γ₀.1 (x.1.1 * x.2))
  have hh : Continuous h := by
    refine Continuous.max ?_ ?_
    · have h1 : Continuous fun x : (I × RisingPath) × I => (x.1.2.1, σ x.1.1 * x.2) := by fun_prop
      exact continuous_eval.comp h1
    · exact γ₀.1.continuous.comp (by fun_prop)
  let k : C((I × RisingPath) × I, LongRay) := ⟨h, hh⟩
  have hmem : ∀ x : I × RisingPath, StrictMono (k.curry x) ∧ k.curry x 0 = ⊥ := by
    rintro ⟨s, γ⟩
    constructor
    · intro a b hab
      change max (γ.1 (σ s * a)) (γ₀.1 (s * a)) < max (γ.1 (σ s * b)) (γ₀.1 (s * b))
      have hs : 0 ≤ s := nonneg s
      rcases eq_or_lt_of_le hs with rfl | hs0
      · have h2 : γ.1 (σ 0 * a) < γ.1 (σ 0 * b) := γ.2.1 (by simpa using hab)
        have h3 : ∀ y, γ₀.1 (0 * y) = ⊥ := fun y => by rw [zero_mul]; exact γ₀.2.2
        rw [h3, h3, max_eq_left bot_le, max_eq_left bot_le]; exact h2
      · have h2 : γ₀.1 (s * a) < γ₀.1 (s * b) := γ₀.2.1 (by
          rw [← Subtype.coe_lt_coe]; push_cast
          exact mul_lt_mul_of_pos_left hab hs0)
        rcases eq_or_lt_of_le (le_one' : s ≤ 1) with rfl | hs1
        · have h3 : ∀ y, γ.1 (σ 1 * y) = ⊥ := fun y => by
            rw [symm_one, zero_mul]; exact γ.2.2
          rw [h3, h3, max_eq_right bot_le, max_eq_right bot_le]; exact h2
        · have h3 : γ.1 (σ s * a) < γ.1 (σ s * b) := γ.2.1 (by
            rw [← Subtype.coe_lt_coe]; push_cast
            refine mul_lt_mul_of_pos_left hab ?_
            have : (s : ℝ) < 1 := hs1
            simp only [coe_symm_eq]; linarith)
          exact max_lt_max h3 h2
    · change max (γ.1 (σ s * 0)) (γ₀.1 (s * 0)) = ⊥
      rw [mul_zero, mul_zero, γ.2.2, γ₀.2.2, max_self]
  refine
    { toFun := fun x => ⟨k.curry x, hmem x⟩
      continuous_toFun := k.curry.continuous.subtype_mk _
      map_zero_left := fun γ => ?_
      map_one_left := fun γ => ?_ }
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change max (γ.1 (σ 0 * t)) (γ₀.1 (0 * t)) = γ.1 t
    rw [symm_zero, one_mul, zero_mul, γ₀.2.2, max_eq_left bot_le]
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change max (γ.1 (σ 1 * t)) (γ₀.1 (1 * t)) = γ₀.1 t
    rw [symm_one, one_mul, zero_mul, γ.2.2, max_eq_right bot_le]

/-! ### Local triviality -/

/-- Build a trivialization from a homeomorphism over an open set. -/
theorem exists_trivialization {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] [Nonempty F] {p : E → B} {U : Set B} (hU : IsOpen U)
    (hpU : IsOpen (p ⁻¹' U)) (h : p ⁻¹' U ≃ₜ U × F) (hp : ∀ x, (h x).1.1 = p x) {x : B}
    (hxU : x ∈ U) : ∃ e : Bundle.Trivialization F p, x ∈ e.baseSet := by
  classical
  exact ⟨
  { toFun e := if he : p e ∈ U then ⟨(h ⟨e, he⟩).1, (h ⟨e, he⟩).2⟩ else ⟨x, Classical.arbitrary F⟩
    invFun xi := h.symm (if hx : xi.1 ∈ U then ⟨xi.1, hx⟩ else ⟨x, hxU⟩, xi.2)
    source := p ⁻¹' U
    target := U ×ˢ Set.univ
    map_source' e (he : p e ∈ U) := by simp [he]
    map_target' _ _ := Subtype.coe_prop _
    left_inv' e (he : p e ∈ U) := by simp [he]
    right_inv' xi := by rintro ⟨hx, -⟩; simpa [hx] using fun k ↦ (k (h.symm _).2).elim
    open_source := hpU
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr <|
      ((continuous_subtype_val.prodMap continuous_id).comp h.continuous).congr
      fun ⟨e, (he : p e ∈ U)⟩ ↦ by simp [Prod.map, he]
    continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr <|
      ((continuous_subtype_val.comp h.symm.continuous).comp (by fun_prop :
        Continuous fun ui ↦ ⟨⟨_, ui.2.1⟩, ui.1.2⟩)).congr fun ⟨⟨x, i⟩, ⟨hx, _⟩⟩ ↦ by simp [hx]
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun e (he : p e ∈ U) := by simp [he, hp] }, hxU⟩

instance : Nonempty IncreasingHomeo := ⟨⟨.id I, strictMono_id, rfl, rfl⟩⟩

theorem continuous_endpoint : Continuous RisingPath.endpoint :=
  Continuous.subtype_mk ((continuous_eval_const (1 : I)).comp continuous_subtype_val) _

section Local

variable (b : LongRay) (hb : ⊥ < b)

theorem path_le (γ : RisingPath) (h : γ.endpoint.1 < b) (t : I) : γ.1 t ≤ b :=
  (γ.2.1.monotone le_one').trans h.le

theorem co_end_pos (γ : RisingPath) : 0 < co b hb (γ.1 1) :=
  co_pos b hb γ.endpoint.2

/-- The normalized path. -/
noncomputable def normalize (γ : RisingPath) : C(I, I) where
  toFun t := ⟨co b hb (γ.1 t) / co b hb (γ.1 1),
    div_nonneg (co_mem b hb _).1 (co_mem b hb _).1,
    (div_le_one (co_end_pos b hb γ)).2 (co_monotone b hb (γ.2.1.monotone le_one'))⟩
  continuous_toFun := Continuous.subtype_mk
    (((continuous_co b hb).comp γ.1.continuous).div_const _) _

theorem continuous_normalize : Continuous (normalize b hb) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div ?_ ?_ fun x => (co_end_pos b hb x.1).ne'
  · refine (continuous_co b hb).comp ?_
    have h1 : Continuous fun x : RisingPath × I => (x.1.1, x.2) := by fun_prop
    exact continuous_eval.comp h1
  · refine (continuous_co b hb).comp ?_
    exact (continuous_eval_const (1 : I)).comp (continuous_subtype_val.comp continuous_fst)

theorem normalize_mem (γ : RisingPath) (h : γ.endpoint.1 < b) :
    StrictMono (normalize b hb γ) ∧ normalize b hb γ 0 = 0 ∧ normalize b hb γ 1 = 1 := by
  refine ⟨fun s t hst => ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact div_lt_div_of_pos_right
      (co_strictMonoOn b hb (path_le b γ h s) (path_le b γ h t) (γ.2.1 hst)) (co_end_pos b hb γ)
  · change co b hb (γ.1 0) / co b hb (γ.1 1) = 0
    rw [γ.2.2, co_bot, zero_div]
  · exact div_self (co_end_pos b hb γ).ne'

/-- The path with given endpoint and given normalization. -/
noncomputable def denorm (x : OpenLongRay × IncreasingHomeo) : C(I, LongRay) where
  toFun t := un b hb (co b hb x.1.1 * (x.2.1 t : ℝ))
  continuous_toFun := (continuous_un b hb).comp
    (continuous_const.mul (continuous_subtype_val.comp x.2.1.continuous))

theorem continuous_denorm : Continuous (denorm b hb) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine (continuous_un b hb).comp (Continuous.mul ?_ ?_)
  · exact (continuous_co b hb).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  · have h1 : Continuous fun x : (OpenLongRay × IncreasingHomeo) × I => (x.1.2.1, x.2) := by
      fun_prop
    exact continuous_subtype_val.comp (continuous_eval.comp h1)

theorem mul_mem' (x : OpenLongRay × IncreasingHomeo) (t : I) :
    co b hb x.1.1 * (x.2.1 t : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (co_mem b hb _).1 (x.2.1 t).2.1,
    (mul_le_of_le_one_left (x.2.1 t).2.1 (co_mem b hb _).2).trans (x.2.1 t).2.2⟩

theorem denorm_one (x : OpenLongRay × IncreasingHomeo) (h : x.1.1 ≤ b) :
    denorm b hb x 1 = x.1.1 := by
  change un b hb (co b hb x.1.1 * (x.2.1 1 : ℝ)) = _
  rw [x.2.2.2.2]
  simp only [Icc.coe_one, mul_one]
  exact un_co b hb h

theorem denorm_mem (x : OpenLongRay × IncreasingHomeo) (h : x.1.1 ≤ b) :
    StrictMono (denorm b hb x) ∧ denorm b hb x 0 = ⊥ := by
  have hpos : 0 < co b hb x.1.1 := co_pos b hb x.1.2
  refine ⟨fun s t hst => ?_, ?_⟩
  · refine un_strictMonoOn b hb (mul_mem' b hb x s) (mul_mem' b hb x t) ?_
    exact mul_lt_mul_of_pos_left (x.2.2.1 hst) hpos
  · change un b hb (co b hb x.1.1 * (x.2.1 0 : ℝ)) = _
    rw [x.2.2.2.1]
    simp only [Icc.coe_zero, mul_zero]
    exact un_zero b hb

/-- The local trivialization over `(0, b)`. -/
noncomputable def localHomeo :
    RisingPath.endpoint ⁻¹' {x | x.1 < b} ≃ₜ ({x : OpenLongRay | x.1 < b} × IncreasingHomeo) where
  toFun γ := (⟨γ.1.endpoint, γ.2⟩, ⟨normalize b hb γ.1, normalize_mem b hb γ.1 γ.2⟩)
  invFun x := ⟨⟨denorm b hb (x.1.1, x.2), denorm_mem b hb (x.1.1, x.2) (le_of_lt x.1.2)⟩, by
    change denorm b hb (x.1.1, x.2) 1 < b
    rw [denorm_one b hb (x.1.1, x.2) (le_of_lt x.1.2)]; exact x.1.2⟩
  left_inv γ := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => ?_))
    change un b hb (co b hb (γ.1.1 1) * (co b hb (γ.1.1 t) / co b hb (γ.1.1 1))) = γ.1.1 t
    rw [mul_div_cancel₀ _ (co_end_pos b hb γ.1).ne']
    exact un_co b hb (path_le b γ.1 γ.2 t)
  right_inv x := by
    have h1 := denorm_one b hb (x.1.1, x.2) (le_of_lt x.1.2)
    have hpos : 0 < co b hb x.1.1.1 := co_pos b hb x.1.1.2
    refine Prod.ext (Subtype.ext (Subtype.ext h1))
      (Subtype.ext (ContinuousMap.ext fun t => Subtype.ext ?_))
    change co b hb (un b hb (co b hb x.1.1.1 * (x.2.1 t : ℝ))) /
      co b hb (denorm b hb (x.1.1, x.2) 1) = _
    rw [h1, co_un b hb (mul_mem' b hb (x.1.1, x.2) t), mul_div_cancel_left₀ _ hpos.ne']
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk
      (continuous_endpoint.comp continuous_subtype_val) _) (Continuous.subtype_mk
      ((continuous_normalize b hb).comp continuous_subtype_val) _)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((continuous_denorm b hb).comp ?_) _) _
    fun_prop

end Local

theorem isLocallyTrivialBundle_endpoint :
    IsLocallyTrivialBundle IncreasingHomeo RisingPath.endpoint := by
  intro x
  obtain ⟨b, hb⟩ := exists_gt x.1
  have hU : IsOpen {y : OpenLongRay | y.1 < b} := isOpen_Iio.preimage continuous_subtype_val
  exact exists_trivialization hU (hU.preimage continuous_endpoint)
    (localHomeo b (bot_le.trans_lt hb)) (fun _ => rfl) hb

/-! ### Compact fibers are impossible -/

theorem isCompact_preimage {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] [CompactSpace F] {p : E → B} (hp : IsLocallyTrivialBundle F p)
    {K : Set B} (hK : IsCompact K) : IsCompact (p ⁻¹' K) := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro G hG
  obtain ⟨x, hxK, hx⟩ := hK.ultrafilter_le_nhds' (G.map p) hG
  obtain ⟨e, he⟩ := hp x
  obtain ⟨f, -, hf⟩ := isCompact_univ.ultrafilter_le_nhds' (G.map fun y => (e y).2) univ_mem
  have hmem : (x, f) ∈ e.target := by rw [e.target_eq]; exact ⟨he, mem_univ _⟩
  have hb : ∀ᶠ y in (G : Filter E), p y ∈ e.baseSet :=
    (show Tendsto p G (𝓝 x) from hx).eventually (e.open_baseSet.mem_nhds he)
  have h1 : Tendsto (fun y => (p y, (e y).2)) G (𝓝 (x, f)) :=
    (show Tendsto p G (𝓝 x) from hx).prodMk_nhds hf
  have h2 := (e.toOpenPartialHomeomorph.continuousAt_symm hmem).tendsto.comp h1
  refine ⟨e.toOpenPartialHomeomorph.symm (x, f), ?_, ?_⟩
  · change p (e.toOpenPartialHomeomorph.symm (x, f)) ∈ K
    rw [e.proj_symm_apply hmem]; exact hxK
  · refine (tendsto_id'.1 (h2.congr' ?_) : (G : Filter E) ≤ _)
    filter_upwards [hb] with y hy
    have hys : y ∈ e.source := e.mem_source.2 hy
    have : (p y, (e y).2) = e y := Prod.ext (e.coe_fst hys).symm rfl
    simp only [Function.comp, this]
    exact e.toOpenPartialHomeomorph.left_inv hys

theorem not_contractible_of_compact_fiber {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [CompactSpace F] {p : E → OpenLongRay} (hp : IsLocallyTrivialBundle F p) :
    ¬ ContractibleSpace E := by
  intro hE
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨e, he⟩ := hp (p y)
    exact e.continuousAt_proj (e.mem_source.2 he)
  obtain ⟨y₀, ⟨K⟩⟩ := id_nullhomotopic E
  have hsurj : Function.Surjective p := by
    obtain ⟨e₀, he₀⟩ := hp (p y₀)
    let f : F := (e₀ y₀).2
    intro x
    obtain ⟨e, he⟩ := hp x
    exact ⟨e.toOpenPartialHomeomorph.symm (x, f), e.proj_symm_apply (by
      rw [e.target_eq]; exact ⟨he, mem_univ _⟩)⟩
  obtain ⟨a, ha⟩ := exists_gt (⊥ : LongRay)
  let p' : {y : E // a ≤ (p y).1} → LongRay := fun y => (p y.1).1
  have hp' : Continuous p' := by fun_prop
  have hcomp : ∀ c, IsCompact (p' ⁻¹' Iic c) := by
    intro c
    have h1 : IsCompact ({x : OpenLongRay | x.1 ∈ Icc a c}) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      convert isCompact_Icc' a c
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, ha.trans_le hx.1⟩, hx, rfl⟩
    have h2 := isCompact_preimage hp h1
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert h2
    ext y; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · intro hy; exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
  refine instability (E := {y : E // a ≤ (p y).1}) (Z := LongRay) p' hp' hcomp ?_ id continuous_id
    Function.injective_id ?_ (fun x => (p (K (x.2, x.1.1))).1) ?_ (fun e => ?_) (p y₀).1
    (fun e => ?_)
  · intro c
    obtain ⟨d, hd⟩ := exists_gt (max a c)
    obtain ⟨y, hy⟩ := hsurj ⟨d, bot_le.trans_lt hd⟩
    have hy' : (p y).1 = d := by rw [hy]
    refine ⟨⟨y, by rw [hy']; exact (le_max_left _ _).trans hd.le⟩, ?_⟩
    change c < (p y).1
    rw [hy']; exact (le_max_right _ _).trans_lt hd
  · intro g hg c
    obtain ⟨d, hd⟩ := exists_bound ((hcomp c).image hg)
    exact ⟨d, fun e he => ⟨g e, hd _ (mem_image_of_mem _ he), rfl⟩⟩
  · exact continuous_subtype_val.comp (hpc.comp (K.continuous.comp (by fun_prop)))
  · change (p (K (0, e.1))).1 = (p e.1).1
    simp
  · refine ⟨(p y₀).1, mem_Iic.2 le_rfl, ?_⟩
    change (p y₀).1 = (p (K (1, e.1))).1
    simp

end LongRay
