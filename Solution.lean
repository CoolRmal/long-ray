import LongRay.Bundle
import LongRay.Altered

/-!
The solution: every statement of `Challenge.lean`, with its proof.
-/

/-! ## The bundle over the open long ray (Baillif, Problem 4.4) -/

/-- The space of rising paths is contractible, and the endpoint map is a locally trivial fiber bundle
over the open long ray whose fiber is the space of increasing homeomorphisms of `[0,1]`. -/
theorem risingPath_contractible_and_bundle :
    ContractibleSpace RisingPath ∧ IsLocallyTrivialBundle IncreasingHomeo RisingPath.endpoint :=
  ⟨LongRay.contractible_risingPath, LongRay.isLocallyTrivialBundle_endpoint⟩

/-- Problem 4.4 as literally stated: there is a locally trivial fiber bundle over the open long ray
with contractible total space. -/
theorem exists_bundle_contractible_total_space :
    ∃ (E F : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace F) (p : E → OpenLongRay),
      IsLocallyTrivialBundle F p ∧ ContractibleSpace E :=
  ⟨RisingPath, IncreasingHomeo, inferInstance, inferInstance, RisingPath.endpoint,
    LongRay.isLocallyTrivialBundle_endpoint, LongRay.contractible_risingPath⟩

/-- With compact fiber this is impossible. -/
theorem no_bundle_with_compact_fiber :
    ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F] [CompactSpace F]
      (p : E → OpenLongRay), IsLocallyTrivialBundle F p → ¬ ContractibleSpace E :=
  fun _ _ _ _ _ _ hp => LongRay.not_contractible_of_compact_fiber hp

/-! ## Long circle (π-Base S196) -/

/-- P20: true -/
theorem S196_sequentiallyCompact :
    SeqCompactSpace LongCircle :=
  LongCircle.seqCompact

/-- P86: false -/
theorem S196_not_homogeneous :
    ¬ Homogeneous LongCircle :=
  LongCircle.not_homogeneous

/-- P89: true -/
theorem S196_fixedPointProperty :
    FixedPointProperty LongCircle :=
  LongCircle.fixedPointProperty

/-- P109: true -/
theorem S196_monotonicallyNormal :
    MonotonicallyNormal LongCircle :=
  LongCircle.monotonicallyNormal

/-- P239: false -/
theorem S196_not_semilocallyContractible :
    ¬ SemilocallyContractible LongCircle :=
  LongCircle.not_semilocallyContractible

/-- P242: true -/
theorem S196_weaklyContractible :
    WeaklyContractible LongCircle :=
  LongCircle.weaklyContractible

/-- P244: true -/
theorem S196_hasCountablePiCharacter :
    HasCountablePiCharacter LongCircle :=
  LongCircle.hasCountablePiCharacter

/-- P108: true -/
theorem S196_hereditarilyCollectionwiseNormal :
    HereditarilyCollectionwiseNormal LongCircle :=
  LongCircle.hereditarilyCollectionwiseNormal

/-- P199: false -/
theorem S196_not_contractible :
    ¬ ContractibleSpace LongCircle :=
  LongCircle.not_contractible

/-- P200: true -/
theorem S196_simplyConnected :
    SimplyConnectedSpace LongCircle :=
  LongCircle.simplyConnected

/-- P224: false -/
theorem S196_not_weaklyLocallyContractible :
    ¬ WeaklyLocallyContractible LongCircle :=
  LongCircle.not_weaklyLocallyContractible

/-- P231: true -/
theorem S196_weaklyLocallySimplyConnected :
    WeaklyLocallySimplyConnected LongCircle :=
  LongCircle.weaklyLocallySimplyConnected

/-! ## Altered long ray (π-Base S40) -/

/-- P10: false -/
theorem S40_not_semiregular :
    ¬ Semiregular AlteredLongRay :=
  AlteredLongRay.not_semiregular

/-- P61: true -/
theorem S40_cozeroComplemented :
    CozeroComplemented AlteredLongRay :=
  AlteredLongRay.cozeroComplemented

/-- P89: true -/
theorem S40_fixedPointProperty :
    FixedPointProperty AlteredLongRay :=
  AlteredLongRay.fixedPointProperty

/-- P103: false -/
theorem S40_not_stronglyKC :
    ¬ StronglyKC AlteredLongRay :=
  AlteredLongRay.not_stronglyKC

/-- P140: false -/
theorem S40_not_kOneSpace :
    ¬ KOneSpace AlteredLongRay :=
  AlteredLongRay.not_kOneSpace

/-- P174: true -/
theorem S40_wellBased :
    WellBased AlteredLongRay :=
  AlteredLongRay.wellBased

/-- P189: true -/
theorem S40_sigmaConnected :
    SigmaConnected AlteredLongRay :=
  AlteredLongRay.sigmaConnected

/-- P194: false -/
theorem S40_not_submetacompact :
    ¬ Submetacompact AlteredLongRay :=
  AlteredLongRay.not_submetacompact

/-- P206: true -/
theorem S40_stronglyChoquet :
    StronglyChoquet AlteredLongRay :=
  AlteredLongRay.stronglyChoquet

/-- P244: false -/
theorem S40_not_hasCountablePiCharacter :
    ¬ HasCountablePiCharacter AlteredLongRay :=
  AlteredLongRay.not_hasCountablePiCharacter

/-- P64: true -/
theorem S40_baireSpace :
    BaireSpace AlteredLongRay :=
  AlteredLongRay.baireSpace

/-- P115: false -/
theorem S40_not_subparacompact :
    ¬ Subparacompact AlteredLongRay :=
  AlteredLongRay.not_subparacompact

/-- P141: false -/
theorem S40_not_kTwoSpace :
    ¬ KTwoSpace AlteredLongRay :=
  AlteredLongRay.not_kTwoSpace

/-- P142: false -/
theorem S40_not_kThreeSpace :
    ¬ KThreeSpace AlteredLongRay :=
  AlteredLongRay.not_kThreeSpace

/-- P148: false -/
theorem S40_not_cgwh :
    ¬ CGWH AlteredLongRay :=
  AlteredLongRay.not_cgwh

/-! ## Weak contractibility (π-Base P242) of the long ray, the open long ray and the long line -/

/-- P242: true -/
theorem S38_weaklyContractible :
    WeaklyContractible LongRay :=
  LongRay.weaklyContractible

/-- P242: true -/
theorem S153_weaklyContractible :
    WeaklyContractible OpenLongRay :=
  LongRay.weaklyContractible_open

/-- P242: true -/
theorem S149_weaklyContractible :
    WeaklyContractible LongLine :=
  LongLine.weaklyContractible
