import TokenAuction.Criterion

/-! A direct two-token specialization of the source assumptions and conclusion.
The two reported probabilities are the coordinates on A and B. -/
noncomputable section
namespace TokenAuction
open Set

def tokenMass (p : ℝ) (token : Bool) := if token then p else 1-p

theorem robust_two_tokens (p x y : ℝ) : Prefer p x y ↔ ∀ token : Bool,
    |tokenMass x token - tokenMass p token| ≤ |tokenMass y token - tokenMass p token| ∧
    0 ≤ (tokenMass x token - tokenMass p token)*(tokenMass y token - tokenMass p token) := by
  constructor
  · intro h t
    cases t with
    | false => exact (prefer_token_formula _ _ _).mp ((prefer_complement p x y).mpr h)
    | true => exact (prefer_token_formula p x y).mp h
  · intro h
    exact (prefer_token_formula p x y).mpr (h true)

structure Admissible (p r : ℝ) (M : Mechanism) : Prop where
  probability : ∀ b c : Bid, M.out b c ∈ Icc 0 1
  measurable : Measurable (fun z : Bid × Bid => M.out z.1 z.2)
  payments : PaymentMonotone p r M
  consistency : Consistent p r M

theorem mechanism_admissible {p r : ℝ} (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    Admissible p r (mechanism p r) :=
  ⟨fun b c => allocation_valid hp hr b.property c.property,
   allocation_measurable p r, (input_conditions p r).1, (input_conditions p r).2⟩

/-- The claimed universal implication, specialized to two bidders and two tokens, is false. -/
theorem two_token_revelation_fails :
    ¬ (∀ A : ℝ → ℝ → Mechanism,
      (∀ p r : ℝ, p ∈ Icc 0 1 → r ∈ Icc 0 1 → Admissible p r (A p r)) →
      ∀ p r : ℝ, p ∈ Icc 0 1 → r ∈ Icc 0 1 → ∃ N : Mechanism,
        MonotoneAllocation p r N ∧ PaymentMonotone p r N ∧ StrategicallyEquivalent (A p r) N) := by
  intro universal
  obtain ⟨N, hm, _, he⟩ := universal mechanism (fun _ _ hp hr => mechanism_admissible hp hr)
    (3/4) (1/4) (by constructor <;> norm_num) (by constructor <;> norm_num)
  exact no_monotone_equivalent ⟨N,hm,he⟩

/-- A price independent of the sampled token implements the expected-price convention
of the original auction model. -/
def expectedPrice (mass : ℝ) (charge : Bool → ℝ) := mass*charge true + (1-mass)*charge false

theorem token_payment_realization (p r : ℝ) (b c : Bid) :
    ∃ charge₁ charge₂ : Bool → ℝ,
      (∀ token, 0 ≤ charge₁ token ∧ 0 ≤ charge₂ token) ∧
      expectedPrice (allocation p r b c) charge₁ = payment p r b c ∧
      expectedPrice (allocation p r b c) charge₂ = payment r p c b := by
  refine ⟨fun _ => payment p r b c,fun _ => payment r p c b,?_,?_,?_⟩
  · intro _
    have hb := (score_bounds b.property).1
    have hc := (score_bounds c.property).1
    have hb' := b.property
    have hc' := c.property
    unfold payment
    constructor <;> positivity
  · unfold expectedPrice; ring
  · unfold expectedPrice; ring

theorem concrete_prices :
    allocation (3/4) (1/4) (1/2) 1=35/72 ∧ allocation (3/4) (1/4) 2 1=35/72 ∧
    payment (3/4) (1/4) (1/2) 1=1/36 ∧ payment (3/4) (1/4) 2 1=1/36 ∧
    payment (1/4) (3/4) 1 (1/2)=1/24 ∧ payment (1/4) (3/4) 1 2=1/48 := by
  norm_num [allocation,mix,share,payment,score]

theorem opponent_rate_specialization (p r : ℝ) :
    mechanism p r = priced (fun x => (1+x)⁻¹) p r := by
  simp [mechanism, priced, payment, div_eq_mul_inv]

end TokenAuction
