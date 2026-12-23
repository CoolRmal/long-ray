import LongRay.Defs

/-!
The challenge: statements only. The `sorry`s are intended; the proofs are in `Solution.lean`.
All definitions are in `LongRay/Defs.lean`.
-/

/-! ## The bundle over the open long ray (Baillif, Problem 4.4) -/

/-- The space of rising paths is contractible, and the endpoint map is a locally trivial fiber bundle
over the open long ray whose fiber is the space of increasing homeomorphisms of `[0,1]`. -/
theorem risingPath_contractible_and_bundle :
    ContractibleSpace RisingPath ∧ IsLocallyTrivialBundle IncreasingHomeo RisingPath.endpoint :=
  sorry

/-- Problem 4.4 as literally stated: there is a locally trivial fiber bundle over the open long ray
with contractible total space. -/
theorem exists_bundle_contractible_total_space :
    ∃ (E F : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace F) (p : E → OpenLongRay),
      IsLocallyTrivialBundle F p ∧ ContractibleSpace E :=
  sorry

/-- With compact fiber this is impossible. -/
theorem no_bundle_with_compact_fiber :
    ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F] [CompactSpace F]
      (p : E → OpenLongRay), IsLocallyTrivialBundle F p → ¬ ContractibleSpace E :=
  sorry

/-! ## Long circle (π-Base S196) -/

/-- P20: true -/
theorem S196_sequentiallyCompact :
    SeqCompactSpace LongCircle :=
  sorry

/-- P86: false -/
theorem S196_not_homogeneous :
    ¬ Homogeneous LongCircle :=
  sorry

/-- P89: true -/
theorem S196_fixedPointProperty :
    FixedPointProperty LongCircle :=
  sorry

/-- P109: true -/
theorem S196_monotonicallyNormal :
    MonotonicallyNormal LongCircle :=
  sorry

/-- P239: false -/
theorem S196_not_semilocallyContractible :
    ¬ SemilocallyContractible LongCircle :=
  sorry

/-- P242: true -/
theorem S196_weaklyContractible :
    WeaklyContractible LongCircle :=
  sorry

/-- P244: true -/
theorem S196_hasCountablePiCharacter :
    HasCountablePiCharacter LongCircle :=
  sorry

/-- P108: true -/
theorem S196_hereditarilyCollectionwiseNormal :
    HereditarilyCollectionwiseNormal LongCircle :=
  sorry

/-- P199: false -/
theorem S196_not_contractible :
    ¬ ContractibleSpace LongCircle :=
  sorry

/-- P200: true -/
theorem S196_simplyConnected :
    SimplyConnectedSpace LongCircle :=
  sorry

/-- P224: false -/
theorem S196_not_weaklyLocallyContractible :
    ¬ WeaklyLocallyContractible LongCircle :=
  sorry

/-- P231: true -/
theorem S196_weaklyLocallySimplyConnected :
    WeaklyLocallySimplyConnected LongCircle :=
  sorry

/-! ## Altered long ray (π-Base S40) -/

/-- P10: false -/
theorem S40_not_semiregular :
    ¬ Semiregular AlteredLongRay :=
  sorry

/-- P61: true -/
theorem S40_cozeroComplemented :
    CozeroComplemented AlteredLongRay :=
  sorry

/-- P89: true -/
theorem S40_fixedPointProperty :
    FixedPointProperty AlteredLongRay :=
  sorry

/-- P103: false -/
theorem S40_not_stronglyKC :
    ¬ StronglyKC AlteredLongRay :=
  sorry

/-- P140: false -/
theorem S40_not_kOneSpace :
    ¬ KOneSpace AlteredLongRay :=
  sorry

/-- P174: true -/
theorem S40_wellBased :
    WellBased AlteredLongRay :=
  sorry

/-- P189: true -/
theorem S40_sigmaConnected :
    SigmaConnected AlteredLongRay :=
  sorry

/-- P194: false -/
theorem S40_not_submetacompact :
    ¬ Submetacompact AlteredLongRay :=
  sorry

/-- P206: true -/
theorem S40_stronglyChoquet :
    StronglyChoquet AlteredLongRay :=
  sorry

/-- P244: false -/
theorem S40_not_hasCountablePiCharacter :
    ¬ HasCountablePiCharacter AlteredLongRay :=
  sorry

/-- P64: true -/
theorem S40_baireSpace :
    BaireSpace AlteredLongRay :=
  sorry

/-- P115: false -/
theorem S40_not_subparacompact :
    ¬ Subparacompact AlteredLongRay :=
  sorry

/-- P141: false -/
theorem S40_not_kTwoSpace :
    ¬ KTwoSpace AlteredLongRay :=
  sorry

/-- P142: false -/
theorem S40_not_kThreeSpace :
    ¬ KThreeSpace AlteredLongRay :=
  sorry

/-- P148: false -/
theorem S40_not_cgwh :
    ¬ CGWH AlteredLongRay :=
  sorry

/-! ## Weak contractibility (π-Base P242) of the long ray, the open long ray and the long line -/

/-- P242: true -/
theorem S38_weaklyContractible :
    WeaklyContractible LongRay :=
  sorry

/-- P242: true -/
theorem S153_weaklyContractible :
    WeaklyContractible OpenLongRay :=
  sorry

/-- P242: true -/
theorem S149_weaklyContractible :
    WeaklyContractible LongLine :=
  sorry
