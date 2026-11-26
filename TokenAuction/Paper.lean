import TokenAuction.Theorem
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.EReal.Basic

/-! Two bidders with scalar reports and two tokens with probability laws in
Mathlib's standard simplex. Token A is coordinate 1. The Boolean indices true
and false label the first and second bidder, respectively. -/
noncomputable section
namespace TokenAuction.Paper
open Set

abbrev Law := stdSimplex ℝ (Fin 2)
abbrev Reports := Bool → Bid

def pair (b c : Bid) (i : Bool) : Bid := if i then b else c

private theorem pair_eta (v : Reports) : pair (v true) (v false) = v := by
  funext i
  cases i <;> rfl

def robust (p q q' : Law) : Prop :=
  ∀ t, |q.val t-p.val t| ≤ |q'.val t-p.val t| ∧
    0 ≤ (q.val t-p.val t)*(q'.val t-p.val t)

private theorem complement (q : Law) : q.val 0 = 1-q.val 1 := by
  have sum : q.val 0 + q.val 1 = 1 := by simpa only [Fin.sum_univ_two] using q.property.2
  linarith

theorem robust_iff_mass (p q q' : Law) : robust p q q' ↔ Prefer (p.val 1) (q.val 1) (q'.val 1) := by
  constructor
  · exact fun h => (prefer_token_formula _ _ _).mpr (h 1)
  · intro h
    unfold robust
    refine Fin.forall_fin_two.2 ⟨?_,?_⟩
    · rw [complement p,complement q,complement q']
      exact (prefer_token_formula _ _ _).mp ((prefer_complement _ _ _).mpr h)
    · exact (prefer_token_formula _ _ _).mp h

theorem robust_closed (p : Law) : IsClosed {z : Law × Law | robust p z.1 z.2} := by
  have C : Continuous (fun q : Law => q.val 1) := (continuous_apply 1).comp continuous_subtype_val
  have C₂ : Continuous (fun z : Law × Law => (z.1.val 1,z.2.val 1)) :=
    (C.comp continuous_fst).prodMk (C.comp continuous_snd)
  simpa only [robust_iff_mass,Set.preimage_ofPred_eq] using (prefer_closed (p.val 1)).preimage C₂

theorem robust_partial_order (p : Law) :
    (∀ q, robust p q q) ∧ (∀ a b c, robust p a b → robust p b c → robust p a c) ∧
    (∀ a b, robust p a b → robust p b a → a=b) := by
  simp only [robust_iff_mass]
  refine ⟨fun _ => prefer_refl _ _,fun _ _ _ => prefer_trans,?_⟩
  intro a b h h'
  apply stdSimplexHomeomorphUnitInterval.injective
  exact Subtype.ext (prefer_antisymm h h')

structure Auction where
  outcome : Reports → Law
  prices : Reports → Bool → ℝ

def scalar (A : Auction) : Mechanism where
  out b c := (A.outcome (pair b c)).val 1
  bill₁ b c := A.prices (pair b c) true
  bill₂ b c := A.prices (pair b c) false

/-- Definition 3.4 on nonnegative real bids. Each bidder has one own-report
map. Equivalence requires equality of probability laws and of expected-price vectors. -/
def Equivalent (A B : Auction) : Prop :=
  ∃ π : Bool → Bid → Bid, ∀ v : Reports,
    A.outcome v = B.outcome (fun i => π i (v i)) ∧
    A.prices v = B.prices (fun i => π i (v i))

theorem vector_equivalence_iff (A B : Auction) :
    Equivalent A B ↔ StrategicallyEquivalent (scalar A) (scalar B) := by
  constructor
  · rintro ⟨π,h⟩
    refine ⟨π true,π false,?_⟩
    intro b c
    obtain ⟨out,prices⟩ := h (pair b c)
    have relabel : (fun i => π i (pair b c i)) = pair (π true b) (π false c) := by
      funext i
      cases i <;> rfl
    rw [relabel] at out prices
    exact ⟨congrArg (fun q : Law => q.val 1) out,congrFun prices true,congrFun prices false⟩
  · rintro ⟨f,g,h⟩
    refine ⟨fun i => if i then f else g,?_⟩
    intro v
    obtain ⟨out,p₁,p₂⟩ := h (v true) (v false)
    let w : Reports := fun i => (if i then f else g) (v i)
    have dest : pair (f (v true)) (g (v false)) = w := pair_eta w
    change (A.outcome (pair (v true) (v false))).val 1 =
      (B.outcome (pair (f (v true)) (g (v false)))).val 1 at out
    change A.prices (pair (v true) (v false)) true = B.prices (pair (f (v true)) (g (v false))) true at p₁
    change A.prices (pair (v true) (v false)) false = B.prices (pair (f (v true)) (g (v false))) false at p₂
    rw [pair_eta v,dest] at out p₁ p₂
    change A.outcome v = B.outcome w ∧ A.prices v = B.prices w
    constructor
    · apply stdSimplexHomeomorphUnitInterval.injective
      exact Subtype.ext out
    · funext i
      cases i with
      | false => exact p₂
      | true => exact p₁

def MonotoneOutcome (p r : Law) (q : Reports → Law) : Prop :=
  (∀ b b' c : Bid, b ≤ b' → robust p (q (pair b' c)) (q (pair b c))) ∧
  (∀ b c c' : Bid, c ≤ c' → robust r (q (pair b c')) (q (pair b c)))

def Monotone (p r : Law) (A : Auction) : Prop := MonotoneOutcome p r A.outcome

theorem monotone_iff (p r : Law) (A : Auction) :
    Monotone p r A ↔ MonotoneAllocation (p.val 1) (r.val 1) (scalar A) := by
  simp only [Monotone,MonotoneOutcome,MonotoneAllocation,scalar,robust_iff_mass]

def PaymentCondition (p r : Law) (A : Auction) : Prop :=
  (∀ b b' c, A.prices (pair b' c) true ≤ A.prices (pair b c) true ↔
    robust p (A.outcome (pair b c)) (A.outcome (pair b' c))) ∧
  (∀ b c c', A.prices (pair b c') false ≤ A.prices (pair b c) false ↔
    robust r (A.outcome (pair b c)) (A.outcome (pair b c')))

def Consistency (p r : Law) (A : Auction) : Prop :=
  (∀ b b' c, robust p (A.outcome (pair b c)) (A.outcome (pair b' c)) →
    ¬ robust p (A.outcome (pair b' c)) (A.outcome (pair b c)) →
    ∀ c', robust p (A.outcome (pair b c')) (A.outcome (pair b' c'))) ∧
  (∀ b c c', robust r (A.outcome (pair b c)) (A.outcome (pair b c')) →
    ¬ robust r (A.outcome (pair b c')) (A.outcome (pair b c)) →
    ∀ b', robust r (A.outcome (pair b' c)) (A.outcome (pair b' c')))

private theorem payment_iff (p r : Law) (A : Auction) :
    PaymentCondition p r A ↔ PaymentMonotone (p.val 1) (r.val 1) (scalar A) := by
  simp only [PaymentCondition,PaymentMonotone,scalar,robust_iff_mass]

theorem input_conditions_iff (p r : Law) (A : Auction) :
    (PaymentCondition p r A ∧ Consistency p r A) ↔
      PaymentMonotone (p.val 1) (r.val 1) (scalar A) ∧ Consistent (p.val 1) (r.val 1) (scalar A) := by
  simp only [PaymentCondition,Consistency,PaymentMonotone,Consistent,scalar,robust_iff_mass]

/-- Turn any probability-valued scalar mechanism into a simplex-valued auction. -/
def realize (M : Mechanism) (valid : ∀ b c, M.out b c ∈ Icc 0 1) : Auction where
  outcome v := stdSimplexHomeomorphUnitInterval.symm ⟨M.out (v true) (v false),valid _ _⟩
  prices v i := if i then M.bill₁ (v true) (v false) else M.bill₂ (v true) (v false)

private theorem scalar_realize (M : Mechanism) (valid : ∀ b c, M.out b c ∈ Icc 0 1) :
    scalar (realize M valid) = M := rfl

private theorem realize_borel (M : Mechanism) (valid : ∀ b c, M.out b c ∈ Icc 0 1)
    (h : Measurable (fun z : Bid × Bid => M.out z.1 z.2)) : Measurable (realize M valid).outcome := by
  have xy : Measurable (fun v : Reports => (v true,v false)) :=
    ((continuous_apply true).prodMk (continuous_apply false)).measurable
  exact stdSimplexHomeomorphUnitInterval.symm.continuous.measurable.comp (h.comp xy).subtype_mk

private theorem scalar_borel (A : Auction) (h : Measurable A.outcome) :
    Measurable (fun z : Bid × Bid => (scalar A).out z.1 z.2) := by
  have block : Continuous (fun z : Bid × Bid => pair z.1 z.2) := by
    apply continuous_pi
    intro i
    cases i with
    | false => exact continuous_snd
    | true => exact continuous_fst
  have coord : Continuous (fun q : Law => q.val 1) := (continuous_apply 1).comp continuous_subtype_val
  exact coord.measurable.comp (h.comp block.measurable)

private theorem valid_output (p r : Law) (b c : Bid) : allocation (p.val 1) (r.val 1) b c ∈ Icc 0 1 :=
  allocation_valid (mem_Icc_of_mem_stdSimplex p.property 1) (mem_Icc_of_mem_stdSimplex r.property 1)
    b.property c.property

def exampleAuction (p r : Law) : Auction := realize (mechanism (p.val 1) (r.val 1)) (valid_output p r)

private theorem scalar_example (p r : Law) :
    scalar (exampleAuction p r) = mechanism (p.val 1) (r.val 1) := rfl

theorem example_inputs (p r : Law) : Measurable (exampleAuction p r).outcome ∧
    PaymentCondition p r (exampleAuction p r) ∧ Consistency p r (exampleAuction p r) := by
  constructor
  · exact realize_borel _ _ (allocation_measurable _ _)
  · apply (input_conditions_iff p r (exampleAuction p r)).2
    rw [scalar_example]
    exact input_conditions _ _

/-- A single target family is allowed to vary with the entire ideal profile.
Within each profile the maps may also depend on both ideals. -/
theorem real_bid_claim_fails :
    ¬(∀ A : Law → Law → Auction,
      (∀ p r, Measurable (A p r).outcome ∧ PaymentCondition p r (A p r) ∧ Consistency p r (A p r)) →
      ∃ B : Law → Law → Auction, ∀ p r, Monotone p r (B p r) ∧
        PaymentCondition p r (B p r) ∧ Equivalent (A p r) (B p r)) := by
  intro universal
  obtain ⟨B,h⟩ := universal exampleAuction example_inputs
  let p := stdSimplexHomeomorphUnitInterval.symm ⟨3/4,by constructor <;> norm_num⟩
  let r := stdSimplexHomeomorphUnitInterval.symm ⟨1/4,by constructor <;> norm_num⟩
  obtain ⟨mon,_,equiv⟩ := h p r
  have hm := (monotone_iff p r (B p r)).mp mon
  have he := (vector_equivalence_iff (exampleAuction p r) (B p r)).mp equiv
  rw [scalar_example] at he
  exact no_monotone_equivalent ⟨scalar (B p r),hm,he⟩

def rateAuction (k : ℝ → ℝ) (p r : Law) : Auction :=
  realize (priced k (p.val 1) (r.val 1)) (valid_output p r)

private theorem scalar_rateAuction (k : ℝ → ℝ) (p r : Law) :
    scalar (rateAuction k p r) = priced k (p.val 1) (r.val 1) := rfl

def HasRepresentation (k : ℝ → ℝ) : Prop :=
  ∃ B : Law → Law → Auction, ∀ p r, Monotone p r (B p r) ∧
    PaymentCondition p r (B p r) ∧ Equivalent (rateAuction k p r) (B p r) ∧ Measurable (B p r).outcome

/-- The whole-family quantifier and the simplex-valued formulation used in the
paper agree with the scalar characterization, including off-image measurability. -/
theorem hasRepresentation_iff_scalar (k : ℝ → ℝ) :
    HasRepresentation k ↔ HasMonotoneRepresentation k := by
  constructor
  · rintro ⟨B,hB⟩ p r hp hr
    let P := stdSimplexHomeomorphUnitInterval.symm ⟨p,hp⟩
    let R := stdSimplexHomeomorphUnitInterval.symm ⟨r,hr⟩
    obtain ⟨mon,pay,equ,borel⟩ := hB P R
    refine ⟨scalar (B P R),(monotone_iff P R _).mp mon,(payment_iff P R _).mp pay,?_,?_,scalar_borel _ borel⟩
    · have h := (vector_equivalence_iff _ _).mp equ
      rw [scalar_rateAuction] at h
      exact h
    · intro b c
      exact mem_Icc_of_mem_stdSimplex ((B P R).outcome (pair b c)).property 1
  · intro h
    have atProfile (p r : Law) : ∃ N : Auction, Monotone p r N ∧ PaymentCondition p r N ∧
        Equivalent (rateAuction k p r) N ∧ Measurable N.outcome := by
      obtain ⟨M,mon,pay,equ,valid,borel⟩ := h (p.val 1) (r.val 1)
        (mem_Icc_of_mem_stdSimplex p.property 1) (mem_Icc_of_mem_stdSimplex r.property 1)
      refine ⟨realize M valid,(monotone_iff p r _).mpr ?_,(payment_iff p r _).mpr ?_,
        (vector_equivalence_iff _ _).mpr ?_,realize_borel M valid borel⟩
      · rwa [scalar_realize]
      · rwa [scalar_realize]
      · rw [scalar_rateAuction,scalar_realize]
        exact equ
    exact ⟨fun p r => Classical.choose (atProfile p r),fun p r => Classical.choose_spec (atProfile p r)⟩

theorem rate_criterion {k : ℝ → ℝ} (pos : ∀ x ≥ 0, 0 < k x) (cont : ContinuousOn k (Ioi 0)) :
    HasRepresentation k ↔ ∀ x ∈ Ioo 0 1, k x = k x⁻¹ :=
  (hasRepresentation_iff_scalar k).trans (representation_iff pos cont)

/-- The proof of Theorem 8.35 allows infinite target prices away from the
image of the reports. Here the target prices take values in the extended
reals and the only target restriction is monotonicity of the allocation. -/
def HasExtendedRepresentation (k : ℝ → ℝ) : Prop :=
  ∃ q : Law → Law → Reports → Law, ∃ z : Law → Law → Reports → Bool → EReal,
    ∀ p r, MonotoneOutcome p r (q p r) ∧ ∃ π : Bool → Bid → Bid, ∀ v : Reports,
      (rateAuction k p r).outcome v = q p r (fun i => π i (v i)) ∧
      ∀ i, ((rateAuction k p r).prices v i : EReal) = z p r (fun j => π j (v j)) i

theorem rate_criterion_extended {k : ℝ → ℝ} (pos : ∀ x ≥ 0, 0 < k x) (cont : ContinuousOn k (Ioi 0)) :
    HasExtendedRepresentation k ↔ ∀ x ∈ Ioo 0 1, k x = k x⁻¹ := by
  constructor
  · rintro ⟨q,z,h⟩
    let p := stdSimplexHomeomorphUnitInterval.symm ⟨3/4,by constructor <;> norm_num⟩
    let r := stdSimplexHomeomorphUnitInterval.symm ⟨1/4,by constructor <;> norm_num⟩
    let N : Auction := ⟨q p r,fun v i => (z p r v i).toReal⟩
    obtain ⟨mono,π,agree⟩ := h p r
    have equiv : Equivalent (rateAuction k p r) N := by
      refine ⟨π,fun v => ⟨(agree v).1,funext fun i => ?_⟩⟩
      exact (EReal.toReal_coe _).symm.trans (congrArg EReal.toReal ((agree v).2 i))
    have scalarEq := (vector_equivalence_iff _ _).mp equiv
    rw [scalar_rateAuction] at scalarEq
    exact reciprocal_rate_necessary cont ((monotone_iff p r N).mp mono) scalarEq
  · intro symmetry
    obtain ⟨B,h⟩ := (rate_criterion pos cont).mpr symmetry
    refine ⟨fun p r => (B p r).outcome,fun p r v i => ((B p r).prices v i : EReal),?_⟩
    intro p r
    obtain ⟨mono,_,⟨π,agree⟩,_⟩ := h p r
    refine ⟨mono,π,fun v => ⟨(agree v).1,fun i => ?_⟩⟩
    exact congrArg (fun t : ℝ => (t : EReal)) (congrFun (agree v).2 i)

end TokenAuction.Paper
