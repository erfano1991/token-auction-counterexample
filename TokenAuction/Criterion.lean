import TokenAuction.Counterexample

/-! A criterion for prices depending multiplicatively on the other bidder's report. -/
noncomputable section
namespace TokenAuction
open Set

/-- The allocation is unchanged. A bidder's price is multiplied by the opponent's rate. -/
def priced (k : ℝ → ℝ) (p r : ℝ) : Mechanism where
  out b c := allocation p r b c
  bill₁ b c := (p-r)^2 * score b * k c
  bill₂ b c := (r-p)^2 * score c * k b

private theorem rate_payment {k : ℝ → ℝ} (hk : ∀ x ≥ 0, 0 < k x)
    (p r : ℝ) (b b' c : Bid) :
    (p-r)^2 * score b' * k c ≤ (p-r)^2 * score b * k c ↔
      Prefer p (allocation p r b c) (allocation p r b' c) := by
  rw [prefer_allocation b.property b'.property c.property,
    mul_le_mul_iff_left₀ (hk c c.property)]
  by_cases h : p = r
  · simp [h]
  · simp [h, mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

theorem priced_inputs {k : ℝ → ℝ} (hk : ∀ x ≥ 0, 0 < k x) (p r : ℝ) :
    PaymentMonotone p r (priced k p r) ∧ Consistent p r (priced k p r) := by
  refine ⟨⟨rate_payment hk p r, ?_⟩,(input_conditions p r).2⟩
  intro b c c'
  change _ ↔ Prefer r (allocation p r b c) (allocation p r b c')
  rw [allocation_swap p r b c, allocation_swap p r b c']
  exact rate_payment hk r p c c' b

def exceptions (k : ℝ → ℝ) : Set ℝ :=
  Ioo 0 1 ∩ (fun x : ℝ => k x - k x⁻¹) ⁻¹' ({0} : Set ℝ)ᶜ

theorem countable_exceptions {k : ℝ → ℝ} {N : Mechanism}
    (hN : MonotoneAllocation (3/4) (1/4) N)
    (he : StrategicallyEquivalent (priced k (3/4) (1/4)) N) : (exceptions k).Countable := by
  obtain ⟨f,g,he⟩ := he
  let one : Bid := ⟨1, by norm_num⟩
  let asSlice (x : exceptions k) : Slice := ⟨x.val,x.property.1⟩
  let low (x : exceptions k) := lowBid (asSlice x)
  let high (x : exceptions k) := highBid (asSlice x)
  apply separated_pairs_countable (fun x => (f (low x)).val) (fun x => (f (high x)).val)
  · intro x hx
    have hfe : f (low x) = f (high x) := Subtype.ext hx
    have hb : (priced k (3/4) (1/4)).bill₂ (low x) one =
        (priced k (3/4) (1/4)).bill₂ (high x) one := by
      rw [(he (low x) one).2.2, (he (high x) one).2.2, hfe]
    change (1/4-3/4 : ℝ)^2 * score 1 * k x.val = (1/4-3/4 : ℝ)^2 * score 1 * k x.val⁻¹ at hb
    have hne := x.property.2
    change k x.val - k x.val⁻¹ ≠ 0 at hne
    apply hne
    norm_num [score] at hb
    linarith
  · intro x y hxy
    exact (reciprocal_labels_separated (by norm_num) hN
      (fun b => (he b one).1.symm) (show asSlice x < asSlice y from hxy)).le

theorem exceptions_open {k : ℝ → ℝ} (hk : ContinuousOn k (Ioi 0)) :
    IsOpen (exceptions k) := by
  have a : ContinuousOn k (Ioo 0 1) := hk.mono (fun _ hx => hx.1)
  have b : ContinuousOn (fun x : ℝ => x⁻¹) (Ioo 0 1) :=
    fun x hx => (continuousAt_inv₀ hx.1.ne').continuousWithinAt
  have c := hk.comp b (fun x hx => inv_pos.mpr hx.1)
  exact (a.sub c).isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl

/-- A monotone equivalent at a single profile forces symmetry. No regularity
or payment monotonicity is required of the target. -/
theorem reciprocal_rate_necessary {k : ℝ → ℝ} (cont : ContinuousOn k (Ioi 0)) {N : Mechanism}
    (mono : MonotoneAllocation (3/4) (1/4) N)
    (equiv : StrategicallyEquivalent (priced k (3/4) (1/4)) N) :
    ∀ x ∈ Ioo 0 1, k x = k x⁻¹ := by
  intro x hx
  by_contra ne
  have hmem : x ∈ exceptions k := ⟨hx, sub_ne_zero.mpr ne⟩
  obtain ⟨l,u,hlu,hsub⟩ := (exceptions_open cont).exists_Ioo_subset ⟨x,hmem⟩
  have hc := (countable_exceptions mono equiv).mono hsub
  exact hlu.not_ge (by simpa using hc)

def foldBid (b : Bid) : Bid :=
  if (b : ℝ) ≤ 1 then b else ⟨(b : ℝ)⁻¹,inv_nonneg.mpr b.property⟩

theorem fold_range : Set.range foldBid = {t : Bid | (t : ℝ) ≤ 1} := by
  ext t
  constructor
  · rintro ⟨b,rfl⟩
    change (foldBid b : ℝ) ≤ 1
    by_cases h : (b : ℝ) ≤ 1
    · simp [foldBid,h]
    · have hb : 1 < (b : ℝ) := lt_of_not_ge h
      simpa only [foldBid,ite_eq_right h] using ((inv_lt_one₀ (zero_lt_one.trans hb)).2 hb).le
  · intro ht
    exact ⟨t,by simp [foldBid,show (t : ℝ) ≤ 1 from ht]⟩

/-- Every label in the image has its own bid as a representative. A second
preimage is exactly a reciprocal bid strictly above one. -/
theorem fold_fiber {t b : Bid} (ht : (t : ℝ) ≤ 1) :
    foldBid b = t ↔ b = t ∨ (1 < (b : ℝ) ∧ (b : ℝ) = (t : ℝ)⁻¹) := by
  by_cases hb : (b : ℝ) ≤ 1
  · simp [foldBid,hb,not_lt.mpr hb]
  · constructor
    · intro h
      have eq : (b : ℝ)⁻¹ = (t : ℝ) := by
        simpa only [foldBid,ite_eq_right hb] using congrArg Subtype.val h
      exact Or.inr ⟨lt_of_not_ge hb,by rw [← eq,inv_inv]⟩
    · rintro (rfl | ⟨_,eq⟩)
      · exact (hb ht).elim
      · apply Subtype.ext
        simp only [foldBid,ite_eq_right hb]
        rw [eq,inv_inv]

theorem fold_not_injective : ¬ Function.Injective foldBid := by
  let half : Bid := ⟨1/2,by norm_num⟩
  let two : Bid := ⟨2,by norm_num⟩
  have same : foldBid half = foldBid two := by
    apply Subtype.ext
    norm_num [foldBid,half,two]
  intro injective
  have wrong := congrArg Subtype.val (injective same)
  norm_num [half,two] at wrong

def capBid (b : Bid) : Bid := ⟨min (b : ℝ) 1, le_min b.property zero_le_one⟩

theorem fold_preserves {k : ℝ → ℝ} (hk : ∀ x ∈ Ioo 0 1, k x = k x⁻¹) (b : Bid) :
    capBid (foldBid b) = foldBid b ∧ score (foldBid b) = score b ∧ k (foldBid b) = k b := by
  by_cases le : (b : ℝ) ≤ 1
  · simp [foldBid,le,capBid]
  · have hb : 1 < (b : ℝ) := lt_of_not_ge le
    have hp : 0 < (b : ℝ) := zero_lt_one.trans hb
    have hi : (b : ℝ)⁻¹ < 1 := (inv_lt_one₀ hp).2 hb
    have he := hk (b : ℝ)⁻¹ ⟨inv_pos.mpr hp,hi⟩
    simp [foldBid, le, capBid, min_eq_left hi.le, score_inv hp, inv_inv] at he ⊢
    exact he

private theorem score_cap_mono {a b : Bid} (h : a ≤ b) : score (capBid a) ≤ score (capBid b) := by
  let x : ℝ := capBid a
  let y : ℝ := capBid b
  have hx : 0 ≤ x := (capBid a).property
  have hy : 0 ≤ y := (capBid b).property
  have hy' : y ≤ 1 := min_le_right _ _
  have hh : x ≤ y := min_le_min_right _ h
  change score x ≤ score y
  apply (div_le_div_iff₀ (by positivity : 0 < (1+x)^2) (by positivity : 0 < (1+y)^2)).2
  have hprod : 0 ≤ 1-x*y := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hy')]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) hprod]

def HasMonotoneRepresentation (k : ℝ → ℝ) : Prop :=
  ∀ p r : ℝ, p ∈ Icc 0 1 → r ∈ Icc 0 1 → ∃ N : Mechanism,
    MonotoneAllocation p r N ∧ PaymentMonotone p r N ∧
    StrategicallyEquivalent (priced k p r) N ∧ (∀ b c, N.out b c ∈ Icc 0 1) ∧
    Measurable (fun z : Bid × Bid => N.out z.1 z.2)

/-- Exact criterion for continuous positive opponent rates in this mechanism family. -/
theorem representation_iff {k : ℝ → ℝ} (pos : ∀ x ≥ 0, 0 < k x)
    (cont : ContinuousOn k (Ioi 0)) :
    HasMonotoneRepresentation k ↔ ∀ x ∈ Ioo 0 1, k x = k x⁻¹ := by
  constructor
  · intro h
    obtain ⟨N,hn,_,he,_,_⟩ := h (3/4) (1/4) (by constructor <;> norm_num) (by constructor <;> norm_num)
    exact reciprocal_rate_necessary cont hn he
  · intro h p r hp hr
    let M := priced k p r
    let N : Mechanism := ⟨fun b c => M.out (capBid b) (capBid c),
      fun b c => M.bill₁ (capBid b) (capBid c), fun b c => M.bill₂ (capBid b) (capBid c)⟩
    refine ⟨N, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨foldBid,foldBid,?_⟩,?_,?_⟩
    · intro b b' c hbb
      exact (prefer_allocation (capBid b').property (capBid b).property (capBid c).property).2
        (Or.inr (score_cap_mono hbb))
    · intro b c c' hcc
      change Prefer r (allocation p r (capBid b) (capBid c')) (allocation p r (capBid b) (capBid c))
      rw [allocation_swap p r (capBid b) (capBid c'), allocation_swap p r (capBid b) (capBid c)]
      exact (prefer_allocation (capBid c').property (capBid c).property (capBid b).property).2
        (Or.inr (score_cap_mono hcc))
    · intro b b' c
      exact (priced_inputs pos p r).1.1 (capBid b) (capBid b') (capBid c)
    · intro b c c'
      exact (priced_inputs pos p r).1.2 (capBid b) (capBid c) (capBid c')
    · intro b c
      obtain ⟨ab,bb,cb⟩ := fold_preserves h b
      obtain ⟨ac,bc,cc⟩ := fold_preserves h c
      simp [M,N,priced,allocation,share,ab,bb,cb,ac,bc,cc]
    · exact fun b c => allocation_valid hp hr (capBid b).property (capBid c).property
    · have hc : Continuous capBid :=
        (continuous_subtype_val.min continuous_const).subtype_mk (fun b => le_min b.property zero_le_one)
      have hc₂ : Continuous (fun z : Bid × Bid => (capBid z.1,capBid z.2)) :=
        (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
      exact (allocation_measurable p r).comp hc₂.measurable

end TokenAuction
