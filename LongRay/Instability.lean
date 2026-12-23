/-
The stability argument behind all non-contractibility results: a homotopy that starts at a
"long" map cannot end at a bounded one.
-/
import LongRay.Basic

open Set Filter Topology unitInterval

namespace LongRay

/-- Iterating a map that moves points up produces a limit point that is approached by any
functions squeezed between consecutive iterates. -/
theorem exists_closing (s : LongRay → LongRay) (hs : ∀ x, x ≤ s x) (a : LongRay) :
    ∃ (u : ℕ → LongRay) (m : LongRay), u 0 = a ∧ (∀ n, u n ≤ m) ∧
      ∀ v : LongRay → LongRay, (∀ x, x ≤ v x ∧ v x ≤ s x) →
        Tendsto (fun n => v (u n)) atTop (𝓝 m) ∧ ∀ n, v (u n) ≤ m := by
  let u : ℕ → LongRay := fun k => Nat.rec a (fun _ b => s b) k
  have hu : ∀ k, u (k + 1) = s (u k) := fun k => rfl
  have hmono : Monotone u := monotone_nat_of_le_succ fun k => by rw [hu]; exact hs _
  obtain ⟨m, hm, hm'⟩ := exists_lim hmono
  refine ⟨u, m, rfl, hm, fun v hv => ⟨?_, fun n => ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm' (hm'.comp (tendsto_add_atTop_nat 1))
      (fun n => (hv _).1) (fun n => ?_)
    change v (u n) ≤ u (n + 1)
    rw [hu]; exact (hv _).2
  · exact (hv _).2.trans (hm (n + 1))

/-- Countably many closed unbounded sets have unbounded intersection. -/
theorem club_iInter (F : ℕ → Set LongRay) (hF : ∀ n, IsClosed (F n))
    (hub : ∀ n a, ∃ x ∈ F n, a < x) (a : LongRay) : ∃ x, a < x ∧ ∀ n, x ∈ F n := by
  choose y hy hy' using hub
  choose s hs using fun x => exists_gt_seq fun n => y n x
  obtain ⟨u, m, h0, hm, h⟩ := exists_closing s (fun x => ((hy' 0 x).trans (hs x 0)).le) a
  have h' := fun n => h (y n) fun x => ⟨(hy' n x).le, (hs x n).le⟩
  refine ⟨m, ?_, fun n => ?_⟩
  · calc a < y 0 a := hy' 0 a
      _ = y 0 (u 0) := by rw [h0]
      _ ≤ m := (h' 0).2 0
  · exact (hF n).mem_of_tendsto (h' n).1 (Eventually.of_forall fun k => hy n _)

theorem instability {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z] [T2Space Z]
    (p : E → LongRay) (hp : Continuous p) (hpc : ∀ c, IsCompact (p ⁻¹' Iic c))
    (hpu : ∀ c, ∃ e, c < p e)
    (q : LongRay → Z) (hq : Continuous q) (hqi : Function.Injective q)
    (hb : ∀ g : E → Z, Continuous g → ∀ c, ∃ d, ∀ e, p e ≤ c → g e ∈ q '' Iic d)
    (H : E × I → Z) (hH : Continuous H) (h0 : ∀ e, H (e, 0) = q (p e))
    (c₁ : LongRay) (h1 : ∀ e, H (e, 1) ∈ q '' Iic c₁) : False := by
  let G : Ultrafilter ℕ := hyperfilter ℕ
  have hG : (G : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- compactness along the ultrafilter
  have hlim : ∀ (e : ℕ → E) (c : LongRay), (∀ n, p (e n) ≤ c) → ∃ e', Tendsto e G (𝓝 e') := by
    intro e c he
    obtain ⟨e', -, h⟩ := (hpc c).ultrafilter_le_nhds' (G.map e)
      (Filter.mem_map.2 (Filter.univ_mem' he))
    exact ⟨e', h⟩
  let B : Set I := {t | ∃ c, ∀ e, H (e, t) ∈ q '' Iic c}
  let F : I → Set LongRay := fun t => {x | ∃ e, p e = x ∧ H (e, t) = q x}
  have hHt : ∀ t, Continuous fun e => H (e, t) := fun t => hH.comp (by fun_prop)
  have hFc : ∀ t, IsClosed (F t) := by
    intro t
    refine IsSeqClosed.isClosed fun x m hx hm => ?_
    choose e he he' using hx
    obtain ⟨c, hc⟩ := exists_gt_seq x
    obtain ⟨e', h⟩ := hlim e c fun n => by rw [he]; exact (hc n).le
    have hm' := hm.mono_left hG
    refine ⟨e', ?_, ?_⟩
    · refine tendsto_nhds_unique ((hp.tendsto e').comp h) (hm'.congr fun n => (he n).symm)
    · refine tendsto_nhds_unique (((hHt t).tendsto e').comp h) ?_
      exact ((hq.tendsto m).comp hm').congr fun n => (he' n).symm
  have key1 : ∀ t, t ∉ B → ∀ a, ∃ x ∈ F t, a < x := by
    intro t ht a
    have ht' : ∀ c, ∃ e, H (e, t) ∉ q '' Iic c := by
      intro c; by_contra! h; exact ht ⟨c, h⟩
    choose d hd using hb _ (hHt t)
    have step : ∀ x, ∃ e w, x < p e ∧ x < w ∧ q w = H (e, t) := by
      intro x
      obtain ⟨e, he⟩ := ht' (max x (d x))
      obtain ⟨w, hw, hw'⟩ := hd (p e) e le_rfl
      refine ⟨e, w, ?_, ?_, hw'⟩
      · by_contra! h
        obtain ⟨w', h1, h2⟩ := hd x e h
        exact he ⟨w', le_trans (mem_Iic.1 h1) (le_max_right x (d x)), h2⟩
      · by_contra! h
        exact he ⟨w, h.trans (le_max_left _ _), hw'⟩
    choose e w h1 h2 h3 using step
    obtain ⟨u, m, hu0, hm, h⟩ := exists_closing (fun x => max (p (e x)) (w x))
      (fun x => (h1 x).le.trans (le_max_left _ _)) a
    have hpe := h (fun x => p (e x)) fun x => ⟨(h1 x).le, le_max_left _ _⟩
    have hw := h w fun x => ⟨(h2 x).le, le_max_right _ _⟩
    obtain ⟨e', he'⟩ := hlim (fun n => e (u n)) m hpe.2
    refine ⟨m, ⟨e', ?_, ?_⟩, ?_⟩
    · exact tendsto_nhds_unique ((hp.tendsto e').comp he') (hpe.1.mono_left hG)
    · refine tendsto_nhds_unique (((hHt t).tendsto e').comp he') ?_
      exact ((hq.tendsto m).comp (hw.1.mono_left hG)).congr fun n => h3 _
    · calc a < p (e a) := h1 a
        _ = p (e (u 0)) := by rw [hu0]
        _ ≤ m := hpe.2 0
  have key2 : ∀ t, (∀ a, ∃ x ∈ F t, a < x) → t ∉ B := by
    rintro t h ⟨c, hc⟩
    obtain ⟨x, ⟨e, -, he⟩, hx⟩ := h c
    obtain ⟨w, hw, hw'⟩ := hc e
    rw [he] at hw'
    exact absurd (hqi hw' ▸ hw : x ≤ c) (not_le.2 hx)
  have hBcl : IsClosed B := by
    refine IsSeqClosed.isClosed fun t t' ht ht' => ?_
    choose c hc using ht
    obtain ⟨d, hd⟩ := exists_gt_seq c
    have hcl : IsClosed (q '' Iic d) := ((isCompact_Iic d).image hq).isClosed
    refine ⟨d, fun e => hcl.mem_of_tendsto
      ((hH.tendsto (e, t')).comp (tendsto_const_nhds.prodMk_nhds ht'))
      (Eventually.of_forall fun n => ?_)⟩
    exact image_mono (Iic_subset_Iic.2 (hd n).le) (hc n e)
  have hBop : IsOpen B := by
    rw [← isClosed_compl_iff]
    refine IsSeqClosed.isClosed fun t t' ht ht' => key2 t' fun a => ?_
    obtain ⟨x, hax, hx⟩ := club_iInter (fun n => F (t n)) (fun n => hFc _)
      (fun n => key1 _ (ht n)) a
    choose e he he' using hx
    obtain ⟨e', h⟩ := hlim e x fun n => (he n).le
    refine ⟨x, ⟨e', ?_, ?_⟩, hax⟩
    · exact tendsto_nhds_unique ((hp.tendsto e').comp h)
        (tendsto_const_nhds.congr fun n => (he n).symm)
    · refine tendsto_nhds_unique
        ((hH.tendsto (e', t')).comp (h.prodMk_nhds (ht'.mono_left hG))) ?_
      exact tendsto_const_nhds.congr fun n => (he' n).symm
  have hB : B = univ := IsClopen.eq_univ ⟨hBcl, hBop⟩ ⟨1, c₁, h1⟩
  obtain ⟨c, hc⟩ : (0 : I) ∈ B := hB ▸ mem_univ _
  obtain ⟨e, he⟩ := hpu c
  obtain ⟨w, hw, hw'⟩ := hc e
  rw [h0] at hw'
  exact absurd (hqi hw' ▸ hw : p e ≤ c) (not_le.2 he)

/-- The long ray is not contractible. -/
theorem not_contractible : ¬ ContractibleSpace LongRay := by
  intro h
  obtain ⟨y, ⟨K⟩⟩ := id_nullhomotopic LongRay
  refine instability (E := LongRay) (Z := LongRay) id continuous_id (fun c => isCompact_Iic c)
    (fun c => exists_gt c) id continuous_id Function.injective_id ?_
    (fun x => K (x.2, x.1)) (K.continuous.comp continuous_swap) (fun e => by simp) y
    (fun e => by simp)
  intro g hg c
  obtain ⟨d, hd⟩ := exists_bound ((isCompact_Iic c).image hg)
  exact ⟨d, fun e he => ⟨g e, hd _ (mem_image_of_mem _ he), rfl⟩⟩

end LongRay
