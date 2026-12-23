/-
Definitions used in the statements. This file contains no theorem of interest:
it is the part a reader has to trust (together with `Challenge.lean`).
-/
import LongRay.Imports

open Set Filter Topology unitInterval
open scoped Ordinal

/-! ## The spaces -/

/-- The long ray `ω₁ × [0,1)` with the lexicographic order (π-Base S38). -/
def LongRay : Type := (ω₁ : Ordinal.{0}).ToType ×ₗ (Ico (0 : ℝ) 1)

namespace LongRay

noncomputable instance : LinearOrder LongRay :=
  inferInstanceAs (LinearOrder ((ω₁ : Ordinal.{0}).ToType ×ₗ (Ico (0 : ℝ) 1)))

/-- The topology of the long ray is the order topology. -/
noncomputable instance : TopologicalSpace LongRay := Preorder.topology LongRay

instance : OrderTopology LongRay := ⟨rfl⟩

/-- The point `(α, t)` of the long ray. -/
def mk (α : (ω₁ : Ordinal.{0}).ToType) (t : Ico (0 : ℝ) 1) : LongRay := toLex (α, t)

instance : Nonempty (ω₁ : Ordinal.{0}).ToType :=
  Ordinal.nonempty_toType_iff.2 (Ordinal.omega_pos 1).ne'

/-- The least element `(0, 0)`. -/
noncomputable instance : OrderBot LongRay where
  bot := mk (WellFounded.min (wellFounded_lt (α := (ω₁ : Ordinal.{0}).ToType)) univ univ_nonempty)
    ⟨0, le_rfl, one_pos⟩
  bot_le := by
    rintro ⟨α, t⟩
    refine Prod.Lex.toLex_le_toLex.2 ?_
    rcases lt_or_eq_of_le (not_lt.1 (WellFounded.not_lt_min
      (wellFounded_lt (α := (ω₁ : Ordinal.{0}).ToType)) univ (mem_univ α))) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, t.2.1⟩

end LongRay

/-- The open long ray: the long ray without its least element (π-Base S153). -/
abbrev OpenLongRay : Type := {x : LongRay // ⊥ < x}

/-- The two-sided long line (π-Base S149): a reversed open long ray followed by a long ray,
with the order topology. -/
def LongLine : Type := OpenLongRayᵒᵈ ⊕ₗ LongRay

namespace LongLine

noncomputable instance : LinearOrder LongLine :=
  inferInstanceAs (LinearOrder (OpenLongRayᵒᵈ ⊕ₗ LongRay))

noncomputable instance : TopologicalSpace LongLine := Preorder.topology LongLine

instance : OrderTopology LongLine := ⟨rfl⟩

end LongLine

/-- The closed long ray `[0, ω₁]`, with the order topology (π-Base S39). -/
abbrev ClosedLongRay : Type := WithTop LongRay

/-- The long circle: the closed long ray with its two endpoints identified,
with the quotient topology (π-Base S196). -/
abbrev LongCircle : Type := Quot (fun x y : ClosedLongRay => x = ⊥ ∧ y = ⊤)

/-- The altered long ray (π-Base S40): the long ray together with one extra point `none = ∞`. -/
def AlteredLongRay : Type := Option LongRay

namespace AlteredLongRay

/-- The long ray as a subset of the altered long ray. -/
def ofRay (x : LongRay) : AlteredLongRay := some x

/-- The extra point. -/
def infty : AlteredLongRay := none

/-- `U` is open iff its trace on the long ray is open and, if `∞ ∈ U`, then for some `α < ω₁`
it contains all points `(β, t)` with `β ≥ α` and `0 < t < 1`. -/
noncomputable instance : TopologicalSpace AlteredLongRay where
  IsOpen U := IsOpen (ofRay ⁻¹' U) ∧
    (infty ∈ U → ∃ α, ∀ β ≥ α, ∀ t : Ico (0 : ℝ) 1, 0 < t.1 → ofRay (LongRay.mk β t) ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ => ⟨Classical.arbitrary _, fun _ _ _ _ => mem_univ _⟩⟩
  isOpen_inter := by
    rintro U V ⟨hU, hU'⟩ ⟨hV, hV'⟩
    refine ⟨hU.inter hV, fun h => ?_⟩
    obtain ⟨a, ha⟩ := hU' h.1
    obtain ⟨b, hb⟩ := hV' h.2
    exact ⟨max a b, fun β hβ t ht =>
      ⟨ha β (le_trans (le_max_left _ _) hβ) t ht, hb β (le_trans (le_max_right _ _) hβ) t ht⟩⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · rintro ⟨U, hU, h⟩
      obtain ⟨a, ha⟩ := (hS U hU).2 h
      exact ⟨a, fun β hβ t ht => ⟨U, hU, ha β hβ t ht⟩⟩

end AlteredLongRay

/-! ## The bundle -/

/-- Strictly increasing paths in the long ray that start at the least element,
with the compact-open topology. -/
abbrev RisingPath : Type := {γ : C(I, LongRay) // StrictMono γ ∧ γ 0 = ⊥}

/-- The endpoint of a rising path. It lies in the open long ray. -/
def RisingPath.endpoint (γ : RisingPath) : OpenLongRay :=
  ⟨γ.1 1, lt_of_eq_of_lt γ.2.2.symm (γ.2.1 one_pos)⟩

/-- Increasing self-homeomorphisms of `[0,1]`, with the compact-open topology. -/
abbrev IncreasingHomeo : Type := {γ : C(I, I) // StrictMono γ ∧ γ 0 = 0 ∧ γ 1 = 1}

/-- `p : E → B` is a locally trivial fiber bundle with fiber `F`. -/
def IsLocallyTrivialBundle {E B : Type*} (F : Type*) [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] (p : E → B) : Prop :=
  ∀ b : B, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet

/-! ## Topological properties that are not in Mathlib (definitions follow π-Base) -/

section Properties

variable (X : Type*) [TopologicalSpace X]

/-- P86 -/
def Homogeneous : Prop := ∀ a b : X, ∃ φ : X ≃ₜ X, φ a = b

/-- P89 -/
def FixedPointProperty : Prop := ∀ f : C(X, X), ∃ x, f x = x

/-- P109, Definition (2) of π-Base. -/
def MonotonicallyNormal : Prop :=
  T1Space X ∧ ∃ μ : X → Set X → Set X,
    (∀ x U, IsOpen U → x ∈ U → IsOpen (μ x U) ∧ x ∈ μ x U) ∧
    (∀ x U y V, IsOpen U → x ∈ U → IsOpen V → y ∈ V → (μ x U ∩ μ y V).Nonempty → x ∈ V ∨ y ∈ U)

/-- P108, in the form with separated families. -/
def HereditarilyCollectionwiseNormal : Prop :=
  ∀ (ι : Type) (F : ι → Set X), (∀ i, Disjoint (F i) (closure (⋃ j ≠ i, F j))) →
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ F i ⊆ U i) ∧ Pairwise (Function.onFun Disjoint U)

/-- P239 -/
def SemilocallyContractible : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, (ContinuousMap.mk (Subtype.val : U → X)).Nullhomotopic

/-- P224 -/
def WeaklyLocallyContractible : Prop := ∀ x : X, ∃ U ∈ 𝓝 x, ContractibleSpace U

/-- P231 -/
def WeaklyLocallySimplyConnected : Prop := ∀ x : X, ∃ U ∈ 𝓝 x, SimplyConnectedSpace U

/-- The unit sphere `S^n` in `ℝ^(n+1)`. -/
abbrev UnitSphere (n : ℕ) : Type := {x : Fin (n + 1) → ℝ // ∑ i, x i ^ 2 = 1}

/-- P242: every map from a sphere `S^n`, `n ≥ 0`, is null-homotopic. -/
def WeaklyContractible : Prop :=
  Nonempty X ∧ ∀ (n : ℕ) (f : C(UnitSphere n, X)),
    f.Nullhomotopic

/-- P244 -/
def HasCountablePiCharacter : Prop :=
  ∀ x : X, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n) ∧ (V n).Nonempty) ∧ ∀ U ∈ 𝓝 x, ∃ n, V n ⊆ U

/-- P10 -/
def Semiregular : Prop :=
  TopologicalSpace.IsTopologicalBasis {O : Set X | IsOpen O ∧ interior (closure O) = O}

/-- P61 -/
def CozeroComplemented : Prop :=
  ∀ f : C(X, ℝ), ∃ g : C(X, ℝ), Disjoint {x | f x ≠ 0} {x | g x ≠ 0} ∧
    Dense ({x | f x ≠ 0} ∪ {x | g x ≠ 0})

/-- P103 -/
def StronglyKC : Prop := ∀ A : Set X, IsCountablyCompact A → IsClosed A

/-- P140 -/
def KOneSpace : Prop :=
  ∀ A : Set X, (∀ K : Set X, IsCompact K → IsClosed ((↑) ⁻¹' A : Set K)) → IsClosed A

/-- P141 -/
def KTwoSpace : Prop :=
  ∀ A : Set X, (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(K, X)),
    IsClosed (f ⁻¹' A)) → IsClosed A

/-- P142 -/
def KThreeSpace : Prop :=
  ∀ A : Set X, (∀ K : Set X, IsCompact K → T2Space K → IsClosed ((↑) ⁻¹' A : Set K)) → IsClosed A

/-- P143 -/
def WeakHausdorff : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(K, X)), IsClosed (range f)

/-- P148 -/
def CGWH : Prop := KTwoSpace X ∧ WeakHausdorff X

/-- P174: each point has a neighborhood base that is totally ordered by inclusion. -/
def WellBased : Prop :=
  ∀ x : X, ∃ B : Set (Set X), (∀ U ∈ B, U ∈ 𝓝 x) ∧ (∀ N ∈ 𝓝 x, ∃ U ∈ B, U ⊆ N) ∧
    IsChain (· ⊆ ·) B

/-- P189: no partition into more than one and at most countably many nonempty closed sets. -/
def SigmaConnected : Prop :=
  ∀ (ι : Type) [Countable ι] (F : ι → Set X), (∀ i, IsClosed (F i) ∧ (F i).Nonempty) →
    Pairwise (Function.onFun Disjoint F) → ⋃ i, F i = univ → Subsingleton ι

/-- `𝒰` is an open cover of `X`. -/
def IsOpenCover' (𝒰 : Set (Set X)) : Prop := (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ

/-- P194 -/
def Submetacompact : Prop :=
  ∀ 𝒰 : Set (Set X), IsOpenCover' X 𝒰 → ∃ 𝒱 : ℕ → Set (Set X),
    (∀ n, IsOpenCover' X (𝒱 n) ∧ ∀ V ∈ 𝒱 n, ∃ U ∈ 𝒰, V ⊆ U) ∧
    ∀ x : X, ∃ n, {V ∈ 𝒱 n | x ∈ V}.Finite

/-- P115: every open cover has a σ-discrete closed refinement. -/
def Subparacompact : Prop :=
  ∀ 𝒰 : Set (Set X), IsOpenCover' X 𝒰 → ∃ 𝒟 : ℕ → Set (Set X),
    (∀ n, ∀ D ∈ 𝒟 n, IsClosed D ∧ ∃ U ∈ 𝒰, D ⊆ U) ∧ ⋃ n, ⋃₀ 𝒟 n = univ ∧
    ∀ n, ∀ x : X, ∃ N ∈ 𝓝 x, {D ∈ 𝒟 n | (D ∩ N).Nonempty}.Subsingleton

/-- P206: Player 2 has a winning strategy `s` in the strong Choquet game. The strategy sees the
list of all moves `(x₀, U₀), …, (xₙ, Uₙ)` of Player 1 and answers `Vₙ`. -/
def StronglyChoquet : Prop :=
  ∃ s : List (X × Set X) → Set X, ∀ (x : ℕ → X) (U : ℕ → Set X),
    (∀ n, IsOpen (U n) ∧ x n ∈ U n) →
    let V : ℕ → Set X := fun n => s ((List.range (n + 1)).map fun i => (x i, U i))
    (∀ n, (∀ m < n, U (m + 1) ⊆ V m) → IsOpen (V n) ∧ x n ∈ V n ∧ V n ⊆ U n) ∧
    ((∀ n, U (n + 1) ⊆ V n) → (⋂ n, U n).Nonempty)

end Properties
