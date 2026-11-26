import TokenAuction.Model

/-! Strategic equivalence preserves all payments under a separate change of coordinates
for each bidder. Even preserving only the second payment is already impossible. -/
noncomputable section
namespace TokenAuction
open Set

structure Mechanism where
  out : Bid → Bid → ℝ
  bill₁ : Bid → Bid → ℝ
  bill₂ : Bid → Bid → ℝ

def mechanism (p r : ℝ) : Mechanism where
  out b c := allocation p r b c
  bill₁ b c := payment p r b c
  bill₂ b c := payment r p c b

def MonotoneAllocation (p r : ℝ) (M : Mechanism) : Prop :=
  (∀ b b' c : Bid, b ≤ b' → Prefer p (M.out b' c) (M.out b c)) ∧
  (∀ b c c' : Bid, c ≤ c' → Prefer r (M.out b c') (M.out b c))

def StrategicallyEquivalent (M N : Mechanism) : Prop :=
  ∃ f g : Bid → Bid, ∀ b c,
    M.out b c = N.out (f b) (g c) ∧
    M.bill₁ b c = N.bill₁ (f b) (g c) ∧ M.bill₂ b c = N.bill₂ (f b) (g c)

def PaymentMonotone (p r : ℝ) (M : Mechanism) : Prop :=
  (∀ b b' c, M.bill₁ b' c ≤ M.bill₁ b c ↔ Prefer p (M.out b c) (M.out b' c)) ∧
  (∀ b c c', M.bill₂ b c' ≤ M.bill₂ b c ↔ Prefer r (M.out b c) (M.out b c'))

def Consistent (p r : ℝ) (M : Mechanism) : Prop :=
  (∀ b b' c, Prefer p (M.out b c) (M.out b' c) → ¬ Prefer p (M.out b' c) (M.out b c) →
    ∀ c', Prefer p (M.out b c') (M.out b' c')) ∧
  (∀ b c c', Prefer r (M.out b c) (M.out b c') → ¬ Prefer r (M.out b c') (M.out b c) →
    ∀ b', Prefer r (M.out b' c) (M.out b' c'))

theorem input_conditions (p r : ℝ) :
    PaymentMonotone p r (mechanism p r) ∧ Consistent p r (mechanism p r) := by
  constructor
  · constructor
    · intro b b' c
      exact payment_preference b.property b'.property c.property
    · intro b c c'
      change _ ↔ Prefer r (allocation p r b c) (allocation p r b c')
      rw [allocation_swap p r b c, allocation_swap p r b c']
      exact payment_preference c.property c'.property b.property
  · constructor
    · intro b b' c h _ c'
      exact consistent b.property b'.property c.property h c' c'.property
    · intro b c c' h _ b'
      change Prefer r (allocation p r b c) (allocation p r b c') at h
      change Prefer r (allocation p r b' c) (allocation p r b' c')
      rw [allocation_swap p r b c, allocation_swap p r b c'] at h
      rw [allocation_swap p r b' c, allocation_swap p r b' c']
      exact consistent c.property c'.property b.property h b' b'.property

theorem score_inv {x : ℝ} (hx : 0 < x) : score x⁻¹ = score x := by
  unfold score
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1+x⁻¹ := by positivity
  field_simp
  ring

/-- The factorization used to compare the scores of the two reciprocal pairs. -/
theorem score_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    score y - score x = (y-x)*(1-x*y)/((1+x)^2*(1+y)^2) := by
  have dx : 1+x ≠ 0 := by linarith
  have dy : 1+y ≠ 0 := by linarith
  unfold score
  field_simp [dx, dy]
  ring

theorem score_strict {x y : ℝ} (hx : 0 < x) (hy : y < 1) (h : x < y) : score x < score y := by
  have hy₀ := hx.trans h
  have hxy : 0 < 1-x*y := by nlinarith [mul_pos hx (sub_pos.mpr hy)]
  apply sub_pos.mp
  rw [score_difference hx.le hy₀.le]
  exact div_pos (mul_pos (sub_pos.mpr h) hxy) (by positivity)

abbrev Slice := Ioo (0 : ℝ) 1

def lowBid (x : Slice) : Bid := ⟨x.val, x.property.1.le⟩
def highBid (x : Slice) : Bid := ⟨x.val⁻¹, inv_nonneg.mpr x.property.1.le⟩

/-- At a fixed opposing bid, weak monotonicity of the target forces strict
ordering of the labels of reports whose scores differ. -/
theorem label_lt_of_score_lt {p r : ℝ} (distinct : p ≠ r) {N : Mechanism}
    (mono : MonotoneAllocation p r N) {f : Bid → Bid} {c target : Bid}
    (preserve : ∀ b, N.out (f b) target = allocation p r b c)
    {a b : Bid} (hs : score a < score b) : f a < f b := by
  by_contra! reverse
  have weak := mono.1 (f b) (f a) target reverse
  rw [preserve a, preserve b] at weak
  rcases (prefer_allocation a.property b.property c.property).mp weak with eq | le
  · exact distinct eq
  · exact hs.not_ge le

/-- Even the larger label of the lower pair is below the smaller label of the
higher pair. The map f is arbitrary. -/
theorem reciprocal_labels_separated {p r : ℝ} (distinct : p ≠ r) {N : Mechanism}
    (mono : MonotoneAllocation p r N) {f : Bid → Bid} {c target : Bid}
    (preserve : ∀ b, N.out (f b) target = allocation p r b c)
    {x y : Slice} (hxy : x < y) :
    max (f (lowBid x) : ℝ) (f (highBid x) : ℝ) <
      min (f (lowBid y) : ℝ) (f (highBid y) : ℝ) := by
  have order {a b : Bid} (hs : score a < score b) : (f a : ℝ) < f b :=
    label_lt_of_score_lt distinct mono preserve hs
  have hs : score (lowBid x) < score (lowBid y) :=
    score_strict x.property.1 y.property.2 hxy
  have hx : score (highBid x) = score (lowBid x) := score_inv x.property.1
  have hy : score (highBid y) = score (lowBid y) := score_inv y.property.1
  exact max_lt (lt_min (order hs) (order (hs.trans_eq hy.symm)))
    (lt_min (order (hx.trans_lt hs)) (order (hx.trans_lt (hs.trans_eq hy.symm))))

theorem separated_pairs_countable {s : Set ℝ} (l r : s → ℝ) (distinct : ∀ x, l x ≠ r x)
    (separated : ∀ x y, x < y → max (l x) (r x) ≤ min (l y) (r y)) : s.Countable := by
  let U := fun x : s => Ioo (min (l x) (r x)) (max (l x) (r x))
  have step {x y : s} (h : x < y) : Disjoint (U x) (U y) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge ((separated x y h).trans ht'.1.le)) ht.2
  have hdis : Pairwise (fun x y => Disjoint (U x) (U y)) := by
    intro x y h
    rcases lt_or_gt_of_ne h with a | a
    · exact step a
    · exact (step a).symm
  have hc : Countable s := hdis.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo) (by
    intro x
    apply Set.nonempty_Ioo.mpr
    rcases lt_or_gt_of_ne (distinct x) with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h])
  exact Set.countable_coe_iff.mp hc

theorem disjoint_intervals_obstruction (l r : Slice → ℝ) (distinct : ∀ x, l x ≠ r x)
    (separated : ∀ x y, x < y → max (l x) (r x) ≤ min (l y) (r y)) : False :=
  (by norm_num : ¬ (Ioo (0 : ℝ) 1).Countable) (separated_pairs_countable l r distinct separated)

/-- One fixed interior preference profile already rules out global strategic equivalence. -/
theorem no_monotone_equivalent :
    ¬ ∃ N : Mechanism, MonotoneAllocation (3/4) (1/4) N ∧
      StrategicallyEquivalent (mechanism (3/4) (1/4)) N := by
  rintro ⟨N, hN, f, g, eqv⟩
  let one : Bid := ⟨1, by norm_num⟩
  apply disjoint_intervals_obstruction (fun x => (f (lowBid x)).val) (fun x => (f (highBid x)).val)
  · intro x heq
    have hf : f (lowBid x) = f (highBid x) := Subtype.ext heq
    have hp : (mechanism (3/4) (1/4)).bill₂ (lowBid x) one =
        (mechanism (3/4) (1/4)).bill₂ (highBid x) one := by
      rw [(eqv (lowBid x) one).2.2, (eqv (highBid x) one).2.2, hf]
    change payment (1/4) (3/4) 1 x.val = payment (1/4) (3/4) 1 x.val⁻¹ at hp
    have hx := x.property.1
    have hxl := x.property.2
    have hi : 1 < x.val⁻¹ := (one_lt_inv_iff₀).mpr ⟨hx,hxl⟩
    have hden : 0 < 1+x.val := by linarith
    have hden' : 0 < 1+x.val⁻¹ := by linarith
    norm_num [payment,score] at hp
    field_simp at hp
    nlinarith [sq_nonneg x.val, mul_pos (sub_pos.mpr hxl) (by linarith : 0 < 1+x.val)]
  · intro x y hxy
    exact (reciprocal_labels_separated (by norm_num) hN
      (fun b => (eqv b one).1.symm) hxy).le

theorem real_bid_counterexample :
    (∀ p r : ℝ, PaymentMonotone p r (mechanism p r) ∧ Consistent p r (mechanism p r) ∧
      Measurable (fun z : Bid × Bid => (mechanism p r).out z.1 z.2)) ∧
    ¬ (∀ p r : ℝ, p ∈ Icc 0 1 → r ∈ Icc 0 1 → ∃ N : Mechanism,
      MonotoneAllocation p r N ∧ StrategicallyEquivalent (mechanism p r) N) := by
  constructor
  · intro p r
    exact ⟨(input_conditions p r).1, (input_conditions p r).2, allocation_measurable p r⟩
  · intro h
    exact no_monotone_equivalent (h (3/4) (1/4) (by constructor <;> norm_num)
      (by constructor <;> norm_num))

end TokenAuction
