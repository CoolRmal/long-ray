/-
Order and topology of the long ray: every initial interval is order isomorphic to `[0,1]`,
and every countable (or compact) set is bounded.
-/
import LongRay.Defs

open Set Filter Topology unitInterval
open scoped Ordinal

namespace LongRay

/-- The index set `ω₁`. -/
abbrev W : Type := (ω₁ : Ordinal.{0}).ToType

theorem countable_Iio_W (a : W) : (Iio a).Countable := by
  have h : (Iio (Ordinal.ToType.toOrd a : Ordinal.{0})).Countable :=
    Cardinal.countable_Iio_of_lt_omega_one (Ordinal.ToType.toOrd a).2
  have : MapsTo (fun b : W => (Ordinal.ToType.toOrd b : Ordinal.{0})) (Iio a)
      (Iio (Ordinal.ToType.toOrd a : Ordinal.{0})) := by
    intro b hb
    have : Ordinal.ToType.toOrd b < Ordinal.ToType.toOrd a :=
      (OrderIso.lt_iff_lt _).2 hb
    exact this
  refine this.countable_of_injOn ?_ h
  intro b _ c _ hbc
  exact (OrderIso.injective _) (Subtype.ext hbc)

theorem not_countable_W : ¬ (univ : Set W).Countable := by
  intro h
  have h1 : Cardinal.mk W ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_univ]; exact Cardinal.le_aleph0_iff_set_countable.2 h
  rw [Cardinal.mk_toType, Ordinal.card_omega] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_aleph_one)

theorem exists_gt_W {s : Set W} (hs : s.Countable) : ∃ b, ∀ a ∈ s, a < b := by
  by_contra! h
  apply not_countable_W
  have : (univ : Set W) ⊆ ⋃ a ∈ s, Iic a := fun b _ => by
    obtain ⟨a, ha, hab⟩ := h b
    exact mem_biUnion ha hab
  refine Countable.mono this (hs.biUnion fun a _ => ?_)
  rw [← insert_Iio]
  exact (countable_Iio_W a).insert a

/-- The zero of `[0,1)`. -/
def z : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩

theorem mk_lt_mk {a b : W} {s t : Ico (0 : ℝ) 1} : mk a s < mk b t ↔ a < b ∨ a = b ∧ s < t :=
  Prod.Lex.toLex_lt_toLex

theorem mk_le_mk {a b : W} {s t : Ico (0 : ℝ) 1} : mk a s ≤ mk b t ↔ a < b ∨ a = b ∧ s ≤ t :=
  Prod.Lex.toLex_le_toLex

theorem exists_mk (x : LongRay) : ∃ a t, x = mk a t := ⟨x.1, x.2, rfl⟩

/-- Countable sets have strict upper bounds. -/
theorem exists_gt_of_countable {s : Set LongRay} (hs : s.Countable) : ∃ c, ∀ x ∈ s, x < c := by
  obtain ⟨b, hb⟩ := exists_gt_W (hs.image fun x : LongRay => x.1)
  refine ⟨mk b z, fun x hx => ?_⟩
  exact mk_lt_mk.2 (Or.inl (hb _ (mem_image_of_mem _ hx)))

theorem exists_gt_seq (u : ℕ → LongRay) : ∃ c, ∀ n, u n < c := by
  obtain ⟨c, hc⟩ := exists_gt_of_countable (countable_range u)
  exact ⟨c, fun n => hc _ (mem_range_self n)⟩

protected theorem exists_gt (x : LongRay) : ∃ c, x < c := by
  obtain ⟨c, hc⟩ := exists_gt_of_countable (countable_singleton x)
  exact ⟨c, hc x rfl⟩

instance : NoMaxOrder LongRay := ⟨LongRay.exists_gt⟩

section Iso

variable (w : W → ℝ)

/-- Total weight strictly below `b`. -/
noncomputable def g (b : W) : ℝ := ∑' c, (Iio b).indicator w c

/-- The coordinate function. -/
noncomputable def coord (x : LongRay) : ℝ := g w x.1 + x.2.1 * w x.1

variable {w}

theorem g_add_le (hw : ∀ a, 0 ≤ w a) (hs : Summable w) {b c : W} (h : b < c) :
    g w b + w b ≤ g w c := by
  classical
  have h1 : w b = ∑' d, ({b} : Set W).indicator w d := by
    rw [tsum_eq_single b]
    · simp
    · intro d hd; simp [hd]
  rw [g, h1, ← (hs.indicator _).tsum_add (hs.indicator _), g]
  refine ((hs.indicator _).add (hs.indicator _)).tsum_le_tsum ?_ (hs.indicator _)
  intro d
  by_cases hd : d < b
  · simp [indicator, hd, hd.ne, hd.trans h]
  · by_cases hd' : d = b
    · subst hd'; simp [indicator, h]
    · by_cases hdc : d < c
      · simp [indicator, hd, hd', hdc, hw]
      · simp [indicator, hd, hd', hdc]

theorem coord_strictMonoOn (hw : ∀ a, 0 ≤ w a) (hs : Summable w) {a : W}
    (hpos : ∀ b < a, 0 < w b) : StrictMonoOn (coord w) {x : LongRay | x.1 < a} := by
  rintro ⟨b, s⟩ hb ⟨c, t⟩ hc hlt
  have hb' : 0 < w b := hpos b hb
  rcases (mk_lt_mk (a := b) (b := c)).1 hlt with h | ⟨h, h'⟩
  · have h1 := g_add_le hw hs h
    have h2 : s.1 * w b < 1 * w b := by gcongr; exact s.2.2
    have h3 : 0 ≤ t.1 * w c := mul_nonneg t.2.1 (hw c)
    change g w b + s.1 * w b < g w c + t.1 * w c
    linarith
  · subst h
    change g w b + s.1 * w b < g w b + t.1 * w b
    have h2 : s.1 * w b < t.1 * w b := by gcongr
    linarith

theorem g_nonneg (hw : ∀ a, 0 ≤ w a) (b : W) : 0 ≤ g w b :=
  tsum_nonneg fun c => indicator_nonneg (fun d _ => hw d) c

theorem coord_surjOn (hw : ∀ a, 0 ≤ w a) (hs : Summable w) {a : W}
    (hpos : ∀ b < a, 0 < w b) (x : LongRay) (hx : x.1 < a) {r : ℝ} (h0 : 0 ≤ r)
    (hr : r < coord w x) : ∃ y ≤ x, coord w y = r := by
  classical
  let S : Set W := {b | r < g w b + w b}
  have hxS : x.1 ∈ S := by
    have : x.2.1 * w x.1 ≤ 1 * w x.1 := by
      have := hw x.1; gcongr; exact x.2.2.2.le
    change r < g w x.1 + w x.1
    have h2 : r < g w x.1 + x.2.1 * w x.1 := hr
    linarith
  let b := WellFounded.min (wellFounded_lt (α := W)) S ⟨_, hxS⟩
  have hbS : r < g w b + w b := WellFounded.min_mem (wellFounded_lt (α := W)) S ⟨_, hxS⟩
  have hbmin : ∀ c < b, g w c + w c ≤ r := by
    intro c hc
    by_contra! h
    exact WellFounded.not_lt_min (wellFounded_lt (α := W)) S h hc
  have hbx : b ≤ x.1 := not_lt.1 (WellFounded.not_lt_min (wellFounded_lt (α := W)) S hxS)
  have hwb : 0 < w b := hpos b (hbx.trans_lt hx)
  have hgb : g w b ≤ r := by
    refine (hs.indicator _).tsum_le_of_sum_le fun s => ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    rcases (s.filter (· ∈ Iio b)).eq_empty_or_nonempty with he | hne
    · rw [he]; simpa using h0
    · set s' := s.filter (· ∈ Iio b)
      let c := s'.max' hne
      have hc : c < b := (Finset.mem_filter.1 (s'.max'_mem hne)).2
      refine le_trans ?_ (hbmin c hc)
      have h1 : ∑ i ∈ s', w i ≤ w c + ∑ i ∈ s'.erase c, w i := by
        rw [Finset.add_sum_erase _ _ (s'.max'_mem hne)]
      have h2 : ∑ i ∈ s'.erase c, w i ≤ g w c := by
        have : ∑ i ∈ s'.erase c, w i = ∑ i ∈ s'.erase c, (Iio c).indicator w i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_erase.1 hi
          rw [indicator_of_mem]
          exact lt_of_le_of_ne (s'.le_max' i hi'.2) hi'.1
        rw [this]
        exact (hs.indicator _).sum_le_tsum _ fun i _ => indicator_nonneg (fun d _ => hw d) i
      linarith
  have ht0 : 0 ≤ (r - g w b) / w b := div_nonneg (by linarith) hwb.le
  have ht1 : (r - g w b) / w b < 1 := by rw [div_lt_one hwb]; linarith
  refine ⟨mk b ⟨_, ht0, ht1⟩, ?_, ?_⟩
  · by_contra! h
    have h3 := coord_strictMonoOn hw hs hpos hx
      (show (mk b ⟨_, ht0, ht1⟩ : LongRay).1 < a from hbx.trans_lt hx) h
    have : coord w (mk b ⟨_, ht0, ht1⟩) = r := by
      change g w b + (r - g w b) / w b * w b = r
      field_simp; ring_nf
    rw [this] at h3
    exact absurd h3 (not_lt.2 hr.le)
  · change g w b + (r - g w b) / w b * w b = r
    field_simp; ring

theorem exists_weight (a : W) :
    ∃ w : W → ℝ, (∀ b, 0 ≤ w b) ∧ Summable w ∧ ∀ b < a, 0 < w b := by
  classical
  have : Countable (Iio a) := (countable_Iio_W a).to_subtype
  obtain ⟨e, he, c, hc, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero (Iio a)
  let v : W → ℝ := fun b => if h : b < a then (e ⟨b, h⟩ : ℝ) else 0
  refine ⟨v, fun b => ?_, ?_, fun b hb => ?_⟩
  · by_cases h : b < a <;> simp [v, h]
  · have h1 : Summable (v ∘ ((↑) : Iio a → W)) := by
      have : v ∘ ((↑) : Iio a → W) = fun i => (e i : ℝ) := by
        funext i; have : (i : W) < a := i.2; simp [v, this]
      rw [this]; exact NNReal.summable_coe.2 hc.summable
    have h2 := (summable_subtype_iff_indicator (s := Iio a) (f := v)).1 h1
    convert h2 using 1
    funext b
    by_cases h : b < a <;> simp [v, indicator, h]
  · simp [v, hb, he]

/-- Every nondegenerate initial interval of the long ray is order isomorphic to `[0,1]`. -/
theorem nonempty_orderIso (x : LongRay) (hx : ⊥ < x) : Nonempty (Icc ⊥ x ≃o I) := by
  obtain ⟨a, ha⟩ := exists_gt_W (countable_singleton x.1)
  obtain ⟨w, hw, hs, hpos⟩ := exists_weight a
  have hxa : x.1 < a := ha _ rfl
  have hsub : Icc ⊥ x ⊆ {y : LongRay | y.1 < a} := by
    intro y hy
    have : y.1 ≤ x.1 := by
      rcases (mk_le_mk (a := y.1) (b := x.1) (s := y.2) (t := x.2)).1 hy.2 with h | h
      exacts [h.le, h.1.le]
    exact this.trans_lt hxa
  have hmono := (coord_strictMonoOn hw hs hpos).mono hsub
  have hb0 : 0 ≤ coord w ⊥ := add_nonneg (g_nonneg hw _) (mul_nonneg (⊥ : LongRay).2.2.1 (hw _))
  have hbot : coord w ⊥ = 0 := by
    by_contra h
    have h1 : 0 < coord w ⊥ := lt_of_le_of_ne hb0 (Ne.symm h)
    obtain ⟨y, hy, hy'⟩ := coord_surjOn hw hs hpos ⊥ (hsub ⟨le_rfl, bot_le⟩) le_rfl h1
    rw [le_bot_iff.1 hy] at hy'
    exact h hy'
  have hpx : 0 < coord w x := by
    rw [← hbot]; exact hmono ⟨le_rfl, bot_le⟩ ⟨bot_le, le_rfl⟩ hx
  have hm2 : StrictMonoOn (fun y => coord w y / coord w x) (Icc ⊥ x) := by
    intro y hy y' hy' h
    exact div_lt_div_of_pos_right (hmono hy hy' h) hpx
  have himg : (fun y => coord w y / coord w x) '' Icc ⊥ x = Icc (0 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · refine div_nonneg ?_ hpx.le
        rw [← hbot]; exact hmono.monotoneOn ⟨le_rfl, bot_le⟩ hy bot_le
      · exact (div_le_one hpx).2 (hmono.monotoneOn hy ⟨bot_le, le_rfl⟩ hy.2)
    · rintro ⟨h0, h1⟩
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact ⟨x, ⟨bot_le, le_rfl⟩, div_self hpx.ne'⟩
      · obtain ⟨y, hy, hy'⟩ := coord_surjOn hw hs hpos x hxa (mul_nonneg h0 hpx.le)
          (show r * coord w x < coord w x by nlinarith)
        exact ⟨y, ⟨bot_le, hy⟩, by simp only [hy']; field_simp⟩
  exact ⟨(hm2.orderIso _ _).trans (Set.orderIsoOfEq _ _ himg)⟩

end Iso

/-- A chosen order isomorphism `[0,x] ≃ [0,1]`. -/
noncomputable def iso (x : LongRay) (hx : ⊥ < x) : Icc ⊥ x ≃o I := (nonempty_orderIso x hx).some

instance ordTop (x y : LongRay) : OrderTopology (Icc x y) := orderTopology_of_ordConnected

/-- The corresponding homeomorphism. -/
noncomputable def homeo (x : LongRay) (hx : ⊥ < x) : Icc ⊥ x ≃ₜ I := (iso x hx).toHomeomorph

theorem isCompact_Icc_bot (x : LongRay) : IsCompact (Icc ⊥ x) := by
  rcases eq_bot_or_bot_lt x with rfl | hx
  · simp
  · rw [isCompact_iff_compactSpace]; exact (homeo x hx).symm.compactSpace

theorem isCompact_Icc' (x y : LongRay) : IsCompact (Icc x y) :=
  (isCompact_Icc_bot y).of_isClosed_subset isClosed_Icc (Icc_subset_Icc_left bot_le)

theorem isCompact_Iic (x : LongRay) : IsCompact (Iic x) := by
  rw [← Icc_bot]; exact isCompact_Icc_bot x

/-- Every nonempty bounded set has a supremum. -/
theorem exists_isLUB {s : Set LongRay} (hs : s.Nonempty) {c : LongRay} (hc : ∀ x ∈ s, x ≤ c) :
    ∃ m, IsLUB s m := by
  have hcl : closure s ⊆ Icc ⊥ c := by
    rw [Icc_bot]; exact closure_minimal hc isClosed_Iic
  obtain ⟨m, hm⟩ := ((isCompact_Icc_bot c).of_isClosed_subset isClosed_closure hcl).exists_isGreatest
    hs.closure
  refine ⟨m, fun x hx => hm.2 (subset_closure hx), fun x hx => ?_⟩
  exact closure_minimal (fun y hy => hx hy) isClosed_Iic hm.1

/-- Every monotone sequence converges to its supremum. -/
theorem exists_lim {u : ℕ → LongRay} (hu : Monotone u) :
    ∃ m, (∀ n, u n ≤ m) ∧ Tendsto u atTop (𝓝 m) := by
  obtain ⟨c, hc⟩ := exists_gt_seq u
  obtain ⟨m, hm⟩ := exists_isLUB (range_nonempty u) (c := c) (by rintro _ ⟨n, rfl⟩; exact (hc n).le)
  exact ⟨m, fun n => hm.1 (mem_range_self n), tendsto_atTop_isLUB hu hm⟩

instance : DenselyOrdered LongRay := by
  refine ⟨fun a b hab => ?_⟩
  have hb : ⊥ < b := bot_le.trans_lt hab
  let e := iso b hb
  obtain ⟨t, h1, h2⟩ := exists_between
    (e.lt_iff_lt.2 (show (⟨a, bot_le, hab.le⟩ : Icc ⊥ b) < ⟨b, bot_le, le_rfl⟩ from hab))
  refine ⟨(e.symm t).1, ?_, ?_⟩
  · have := e.symm.lt_iff_lt.2 h1; rw [e.symm_apply_apply] at this; exact this
  · have := e.symm.lt_iff_lt.2 h2; rw [e.symm_apply_apply] at this; exact this

theorem isPreconnected_Iic (x : LongRay) : IsPreconnected (Iic x) := by
  rcases eq_bot_or_bot_lt x with rfl | hx
  · simpa using isPreconnected_singleton
  · rw [← Icc_bot, isPreconnected_iff_preconnectedSpace]
    have := (homeo x hx).symm.surjective.connectedSpace (homeo x hx).symm.continuous
    infer_instance

theorem isPreconnected_Icc' (a b : LongRay) : IsPreconnected (Icc a b) := by
  have : Icc a b = (fun x => max a x) '' Iic b ∩ Iic (max a b) ∩ (if a ≤ b then univ else ∅) := by
    split_ifs with h
    · ext y; constructor
      · intro hy
        exact ⟨⟨⟨y, hy.2, max_eq_right hy.1⟩, hy.2.trans (le_max_right _ _)⟩, trivial⟩
      · rintro ⟨⟨⟨x, hx, rfl⟩, -⟩, -⟩
        exact ⟨le_max_left _ _, max_le h hx⟩
    · simp [Icc_eq_empty h]
  by_cases h : a ≤ b
  · have h2 : Icc a b = (fun x => max a x) '' Iic b := by
      ext y; constructor
      · intro hy; exact ⟨y, hy.2, max_eq_right hy.1⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨le_max_left _ _, max_le h hx⟩
    rw [h2]
    exact (isPreconnected_Iic b).image _ (continuous_const.max continuous_id).continuousOn
  · rw [Icc_eq_empty h]; exact isPreconnected_empty

theorem isPreconnected_of_ordConnected {s : Set LongRay} (hs : s.OrdConnected) :
    IsPreconnected s := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  rcases le_total x y with h | h
  · exact ⟨Icc x y, hs.out hx hy, ⟨le_rfl, h⟩, ⟨h, le_rfl⟩, isPreconnected_Icc' _ _⟩
  · exact ⟨Icc y x, hs.out hy hx, ⟨h, le_rfl⟩, ⟨le_rfl, h⟩, isPreconnected_Icc' _ _⟩

instance : PreconnectedSpace LongRay :=
  ⟨isPreconnected_of_ordConnected ordConnected_univ⟩

instance : ConnectedSpace LongRay := { toNonempty := ⟨⊥⟩ }

theorem Iic_mem_nhds' {x c : LongRay} (h : x < c) : Iic c ∈ 𝓝 x := Iic_mem_nhds h

instance : LocallyCompactSpace LongRay := by
  have : WeaklyLocallyCompactSpace LongRay := ⟨fun x => by
    obtain ⟨c, hc⟩ := exists_gt x
    exact ⟨Iic c, isCompact_Iic c, Iic_mem_nhds hc⟩⟩
  infer_instance

/-- Compact sets are bounded. -/
theorem exists_bound {K : Set LongRay} (hK : IsCompact K) : ∃ c, ∀ x ∈ K, x ≤ c := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, by simp⟩
  · obtain ⟨m, hm⟩ := hK.exists_isGreatest hne
    exact ⟨m, hm.2⟩

/-- σ-compact sets are bounded. -/
theorem exists_bound_sigma {K : Set LongRay} (hK : IsSigmaCompact K) : ∃ c, ∀ x ∈ K, x ≤ c := by
  obtain ⟨k, hk, rfl⟩ := hK
  choose c hc using fun n => exists_bound (hk n)
  obtain ⟨d, hd⟩ := exists_gt_seq c
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  exact (hc n x hn).trans (hd n).le

instance : FirstCountableTopology LongRay := by
  refine ⟨fun x => ?_⟩
  obtain ⟨c, hc⟩ := exists_gt x
  have hb : ⊥ < c := bot_le.trans_lt hc
  have : SecondCountableTopology (Icc ⊥ c) := (homeo c hb).secondCountableTopology
  have hmem : Icc ⊥ c ∈ 𝓝 x := by rw [Icc_bot]; exact Iic_mem_nhds hc
  have := map_nhds_subtype_coe_eq_nhds (p := fun y => y ∈ Icc ⊥ c) ⟨bot_le, hc.le⟩ hmem
  rw [← this]
  infer_instance

/-- Every sequence in the long ray has a convergent subsequence. -/
instance : SeqCompactSpace LongRay := by
  refine ⟨fun u _ => ?_⟩
  obtain ⟨c, hc⟩ := exists_gt_seq u
  obtain ⟨a, -, φ, hφ, h⟩ := (isCompact_Iic c).tendsto_subseq (fun n => (hc n).le)
  exact ⟨a, trivial, φ, hφ, h⟩

/-- Real functions on the long ray are eventually constant. -/
theorem eventually_const (f : LongRay → ℝ) (hf : Continuous f) :
    ∃ a c, ∀ x, a ≤ x → f x = c := by
  have key : ∀ n : ℕ, ∃ a, ∀ x y, a ≤ x → a ≤ y → dist (f x) (f y) ≤ 1 / (n + 1) := by
    intro n
    by_contra! h
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    choose p q hp hq hpq using h
    choose s hs1 using fun a => exists_gt (max (p a) (q a))
    let u : ℕ → LongRay := fun k => Nat.rec ⊥ (fun _ a => s a) k
    have hu : ∀ k, u (k + 1) = s (u k) := fun k => rfl
    have hup : ∀ k, u k ≤ p (u k) ∧ p (u k) ≤ u (k + 1) := fun k =>
      ⟨hp _, by rw [hu]; exact (le_max_left _ _).trans (hs1 _).le⟩
    have huq : ∀ k, u k ≤ q (u k) ∧ q (u k) ≤ u (k + 1) := fun k =>
      ⟨hq _, by rw [hu]; exact (le_max_right _ _).trans (hs1 _).le⟩
    have hmono : Monotone u := monotone_nat_of_le_succ fun k => (hup k).1.trans (hup k).2
    obtain ⟨m, -, hm⟩ := exists_lim hmono
    have hm' := hm.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun k => p (u k)) atTop (𝓝 m) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hm hm' (fun k => (hup k).1) (fun k => (hup k).2)
    have h2 : Tendsto (fun k => q (u k)) atTop (𝓝 m) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hm hm' (fun k => (huq k).1) (fun k => (huq k).2)
    have h3 := ((hf.tendsto m).comp h1).dist ((hf.tendsto m).comp h2)
    rw [dist_self] at h3
    obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hn)).exists
    exact absurd hk (not_lt.2 (hpq (u k)).le)
  choose a ha using key
  obtain ⟨b, hb⟩ := exists_gt_seq a
  refine ⟨b, f b, fun x hx => ?_⟩
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have := ha n x b ((hb n).le.trans hx) (hb n).le
  linarith

/-- Continuous images of compact spaces are bounded. -/
theorem exists_bound_map {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : C(K, LongRay)) :
    ∃ c, ∀ x, f x ≤ c := by
  obtain ⟨c, hc⟩ := exists_bound (isCompact_range f.continuous)
  exact ⟨c, fun x => hc _ (mem_range_self x)⟩

/-- The ordinal points `(α, 0)`. -/
def ordPts : Set LongRay := {x | x.2 = z}

theorem exists_ordPt_gt (x : LongRay) : ∃ y ∈ ordPts, x < y := by
  obtain ⟨b, hb⟩ := exists_gt_W (countable_singleton x.1)
  exact ⟨mk b z, rfl, mk_lt_mk.2 (Or.inl (hb _ rfl))⟩

end LongRay
