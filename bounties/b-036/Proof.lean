import AmmMath.TickMath

open AmmMath.TickMath in
private theorem mulShift_gap (r1 r2 c : Nat) (h : r2 ≤ r1) :
    mulShift (r1 - r2) c + mulShift r2 c ≤ mulShift r1 c := by
  unfold mulShift
  have hq : 0 < Q64 := by unfold Q64; decide
  have h1 := Nat.div_mul_le_self ((r1 - r2) * c) Q64
  have h2 := Nat.div_mul_le_self (r2 * c) Q64
  have hsum : (r1 - r2) * c + r2 * c = r1 * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul]
  omega

open AmmMath.TickMath in
private theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

open AmmMath.TickMath in
private theorem mulShift_mono' (r1 r2 c : Nat) (h : r1 ≤ r2) : mulShift r1 c ≤ mulShift r2 c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

open AmmMath.TickMath in
private theorem applyAll_mono (l : List (Nat × Nat)) (r1 r2 : Nat) (h : r1 ≤ r2) :
    applyAll l r1 ≤ applyAll l r2 := by
  induction l generalizing r1 r2 with
  | nil => exact h
  | cons p rest ih => exact ih _ _ (mulShift_mono' r1 r2 p.2 h)

open AmmMath.TickMath in
private theorem applyBits_gap (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r1 r2 : Nat) (h : r2 ≤ r1) :
    applyAll l (r1 - r2) + applyBits a l r2 ≤ applyBits a l r1 := by
  induction l generalizing r1 r2 with
  | nil => simp only [applyAll, applyBits]; omega
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    by_cases hb : a.testBit i = true
    · simp only [hb, ↓reduceIte]
      have hm : mulShift r2 c ≤ mulShift r1 c := mulShift_mono' r2 r1 c h
      have hgap := mulShift_gap r1 r2 c h
      have h1 : applyAll rest (mulShift (r1 - r2) c) ≤
          applyAll rest (mulShift r1 c - mulShift r2 c) :=
        applyAll_mono rest _ _ (by omega)
      have h2 := ih hrest (mulShift r1 c) (mulShift r2 c) hm
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have h1 : applyAll rest (mulShift (r1 - r2) c) ≤ applyAll rest (r1 - r2) :=
        applyAll_mono rest _ _ (mulShift_le_self' _ _ hc)
      have h2 := ih hrest r1 r2 h
      omega

open AmmMath.TickMath in
private theorem applyBits_congr (a b : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) :
    applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits, h (i, c) (List.mem_cons_self ..)]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

open AmmMath.TickMath in
private theorem applyBits_append (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

open AmmMath.TickMath in
private theorem factors_le' : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

/-- Find the lowest zero bit of `a` (starting from 0, bounded by fuel). -/
private def firstZeroBit (a : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if a % 2 = 0 then 0 else 1 + firstZeroBit (a / 2) fuel

private theorem testBit_add_one_of_firstZeroBit (n a : Nat) (ha : a + 1 < 2 ^ n) :
    let k := firstZeroBit a n
    k < n ∧
    (∀ i < k, a.testBit i = true ∧ (a + 1).testBit i = false) ∧
    (a.testBit k = false ∧ (a + 1).testBit k = true) ∧
    (∀ i, k < i → a.testBit i = (a + 1).testBit i) := by
  induction n generalizing a with
  | zero => simp at ha
  | succ m ih =>
    unfold firstZeroBit
    by_cases heven : a % 2 = 0
    · simp only [heven, ↓reduceIte]
      refine ⟨Nat.zero_lt_succ m, fun i hi => by omega, ?_, ?_⟩
      · constructor
        · simp [Nat.testBit_zero, heven]
        · simp [Nat.testBit_zero]; omega
      · intro i hi
        cases i with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (a + 1) / 2 = a / 2 := by omega
          rw [hdiv]
    · simp only [heven, ↓reduceIte]
      have hdiv_lt : a / 2 + 1 < 2 ^ m := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      obtain ⟨hk, hlt, heq, hgt⟩ := ih (a / 2) hdiv_lt
      have hdiv_add : (a + 1) / 2 = a / 2 + 1 := by omega
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          constructor
          · simp [Nat.testBit_zero]; omega
          · simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_add]
          exact hlt j (by omega)
      · rw [Nat.add_comm 1, Nat.testBit_succ, Nat.testBit_succ, hdiv_add]
        exact heq
      · intro i hi
        cases i with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_add]
          exact hgt j (by omega)

open AmmMath.TickMath in
private theorem ratioAtAbsTick_succ_lt (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have ha19 : a + 1 < 2 ^ 19 := by omega
  obtain ⟨hk, hlt, heq, hgt⟩ := testBit_add_one_of_firstZeroBit 19 a ha19
  generalize firstZeroBit a 19 = k at hk hlt heq hgt
  have hsplit : FACTORS = FACTORS.take k ++ FACTORS.drop k := (List.take_append_drop k FACTORS).symm
  have hdrop_le : ∀ p ∈ FACTORS.drop k, p.2 ≤ Q64 := fun p hp =>
    factors_le' p (List.mem_of_mem_drop hp)
  -- For any concrete k < 19, bits 0..k-1 are all 1 in a and all 0 in a+1, bit k is 0 in a and 1 in a+1,
  -- and bits > k agree between a and a+1.
  have hstep : ∀ (k0 : Nat), k = k0 → k0 < 19 →
      let A := applyBits (2 ^ k0 - 1) (FACTORS.take k0) (if (2 ^ k0 - 1).testBit 0 then BIT0_FACTOR else Q64)
      let B := applyBits (2 ^ k0) (FACTORS.take k0) (if (2 ^ k0).testBit 0 then BIT0_FACTOR else Q64)
      B ≤ A → 0 < applyAll (FACTORS.drop k0) (A - B) →
      ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
    intro k0 hk0 _ A B hBA hgap
    subst hk0
    have ha_init : (if a.testBit 0 then BIT0_FACTOR else Q64) =
        (if (2 ^ k - 1).testBit 0 then BIT0_FACTOR else Q64) := by
      cases k with
      | zero => simp [heq.1]
      | succ j =>
        have h0 := (hlt 0 (Nat.zero_lt_succ j)).1
        have h2 : (2 ^ (j + 1) - 1).testBit 0 = true := by
          have hpos : 0 < 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
          have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [Nat.testBit_zero]
          exact decide_eq_true (by omega)
        simp [h0, h2]
    have ha1_init : (if (a + 1).testBit 0 then BIT0_FACTOR else Q64) =
        (if (2 ^ k).testBit 0 then BIT0_FACTOR else Q64) := by
      cases k with
      | zero => simp [heq.2]
      | succ j =>
        have h0 := (hlt 0 (Nat.zero_lt_succ j)).2
        have h2 : (2 ^ (j + 1)).testBit 0 = false := by
          have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [Nat.testBit_zero]
          exact decide_eq_false (by omega)
        simp [h0, h2]
    have htake_a : ∀ p ∈ FACTORS.take k, a.testBit p.1 = (2 ^ k - 1).testBit p.1 := by
      intro p hp
      have hmem : p ∈ FACTORS := List.mem_of_mem_take hp
      have hidx : 1 ≤ p.1 ∧ p.1 ≤ k := by
        have hlen : (FACTORS.take k).length ≤ k := List.length_take_le k FACTORS
        -- Check directly by index in FACTORS: element at index j has p.1 = j + 1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        rw [List.getElem_take]
        have hj18 : j < 18 := by
          have : (FACTORS.take k).length ≤ FACTORS.length := List.length_take_le' k FACTORS
          simp [FACTORS] at this; omega
        have hjk : j < k := by omega
        have hfst : (FACTORS[j]'(by simp [FACTORS]; omega)).1 = j + 1 := by
          match j, hj18 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
          | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
          | _ + 18, h => omega
        omega
      by_cases hpk : p.1 = k
      · rw [hpk, heq.1]
        have hpow_lt : 2 ^ k - 1 < 2 ^ k := by
          have : 0 < 2 ^ k := Nat.two_pow_pos k; omega
        exact (Nat.testBit_lt_two_pow hpow_lt).symm
      · have hplt : p.1 < k := by omega
        rw [(hlt p.1 hplt).1]
        have hbit : (2 ^ k - 1).testBit p.1 = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hplt
        exact hbit.symm
    have htake_a1 : ∀ p ∈ FACTORS.take k, (a + 1).testBit p.1 = (2 ^ k).testBit p.1 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [List.getElem_take]
      have hj18 : j < 18 := by
        have hlen : (FACTORS.take k).length ≤ FACTORS.length := List.length_take_le' k FACTORS
        have hfl : FACTORS.length = 18 := rfl
        omega
      have hjk : j < k := by
        have : (FACTORS.take k).length ≤ k := List.length_take_le k FACTORS; omega
      have hfst : (FACTORS[j]'(by simp [FACTORS]; omega)).1 = j + 1 := by
        match j, hj18 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
        | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
        | _ + 18, h => omega
      rw [hfst]
      by_cases hpk : j + 1 = k
      · rw [hpk, heq.2, Nat.testBit_two_pow_self]
      · have hplt : j + 1 < k := by omega
        rw [(hlt (j + 1) hplt).2, Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hplt]
    have hdrop_eq : ∀ p ∈ FACTORS.drop k, (a + 1).testBit p.1 = a.testBit p.1 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [List.getElem_drop]
      have hkj18 : k + j < 18 := by
        rw [List.length_drop] at hj; simp [FACTORS] at hj; omega
      have hfst : (FACTORS[k + j]'(by simp [FACTORS]; omega)).1 = k + j + 1 := by
        generalize hm : k + j = m at hkj18 ⊢
        match m, hkj18 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
        | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => rfl
        | _ + 18, h => omega
      rw [hfst]
      exact (hgt (k + j + 1) (by omega)).symm
    have hA_eq : ratioAtAbsTick a = applyBits a (FACTORS.drop k) A :=
      calc ratioAtAbsTick a
        _ = applyBits a (FACTORS.take k ++ FACTORS.drop k) (if a.testBit 0 then BIT0_FACTOR else Q64) := by
              unfold ratioAtAbsTick; exact congrArg (fun l => applyBits a l _) hsplit
        _ = applyBits a (FACTORS.drop k) A := by
              rw [applyBits_append, ha_init, applyBits_congr a (2 ^ k - 1) (FACTORS.take k) _ htake_a]
    have hB_eq : ratioAtAbsTick (a + 1) = applyBits a (FACTORS.drop k) B :=
      calc ratioAtAbsTick (a + 1)
        _ = applyBits (a + 1) (FACTORS.take k ++ FACTORS.drop k) (if (a + 1).testBit 0 then BIT0_FACTOR else Q64) := by
              unfold ratioAtAbsTick; exact congrArg (fun l => applyBits (a + 1) l _) hsplit
        _ = applyBits a (FACTORS.drop k) B := by
              rw [applyBits_append, ha1_init, applyBits_congr (a + 1) (2 ^ k) (FACTORS.take k) _ htake_a1,
                  applyBits_congr (a + 1) a (FACTORS.drop k) B hdrop_eq]
    rw [hA_eq, hB_eq]
    have hg := applyBits_gap a (FACTORS.drop k) hdrop_le A B hBA
    omega
  match hk_val : k, hk with
  | 0, _  => exact hstep 0  hk_val (by omega) (by decide) (by decide)
  | 1, _  => exact hstep 1  hk_val (by omega) (by decide) (by decide)
  | 2, _  => exact hstep 2  hk_val (by omega) (by decide) (by decide)
  | 3, _  => exact hstep 3  hk_val (by omega) (by decide) (by decide)
  | 4, _  => exact hstep 4  hk_val (by omega) (by decide) (by decide)
  | 5, _  => exact hstep 5  hk_val (by omega) (by decide) (by decide)
  | 6, _  => exact hstep 6  hk_val (by omega) (by decide) (by decide)
  | 7, _  => exact hstep 7  hk_val (by omega) (by decide) (by decide)
  | 8, _  => exact hstep 8  hk_val (by omega) (by decide) (by decide)
  | 9, _  => exact hstep 9  hk_val (by omega) (by decide) (by decide)
  | 10, _ => exact hstep 10 hk_val (by omega) (by decide) (by decide)
  | 11, _ => exact hstep 11 hk_val (by omega) (by decide) (by decide)
  | 12, _ => exact hstep 12 hk_val (by omega) (by decide) (by decide)
  | 13, _ => exact hstep 13 hk_val (by omega) (by decide) (by decide)
  | 14, _ => exact hstep 14 hk_val (by omega) (by decide) (by decide)
  | 15, _ => exact hstep 15 hk_val (by omega) (by decide) (by decide)
  | 16, _ => exact hstep 16 hk_val (by omega) (by decide) (by decide)
  | 17, _ => exact hstep 17 hk_val (by omega) (by decide) (by decide)
  | 18, _ => exact hstep 18 hk_val (by omega) (by decide) (by decide)
  | _ + 19, h => omega

open AmmMath.TickMath in
private theorem inv_strictAnti (r' r : Nat) (hpos : 0 < r') (hlt : r' < r) (hle : r ≤ Q64) :
    U128_MAX / r < U128_MAX / r' := by
  have hrpos : 0 < r := by omega
  let q := U128_MAX / r
  have hqmul : q * r ≤ U128_MAX := Nat.div_mul_le_self U128_MAX r
  have hqge : Q64 - 1 ≤ q := by
    rw [Nat.le_div_iff_mul_le hrpos]
    have h1 : (Q64 - 1) * r ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul_left _ hle
    have h2 : (Q64 - 1) * Q64 ≤ U128_MAX := by unfold Q64 U128_MAX; decide
    omega
  have hstep : (q + 1) * r' ≤ U128_MAX := by
    have h1 : (q + 1) * r' ≤ (q + 1) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (q + 1) * (r - 1) + (q + 1) = (q + 1) * r := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hrpos]
    have h3 : (q + 1) * r = q * r + r := Nat.succ_mul q r
    omega
  have hle' : q + 1 ≤ U128_MAX / r' := (Nat.le_div_iff_mul_le hpos).2 hstep
  omega

open AmmMath.TickMath in
private theorem sqrtPriceAtTick_step (t : Int) (hlo : MIN_TICK ≤ t) (hhi : t < MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  by_cases hneg : t + 1 ≤ 0
  · -- both t < t+1 ≤ 0: natAbs (t+1) + 1 = natAbs t
    have h1 : ¬ (0 < t) := by omega
    have h2 : ¬ (0 < t + 1) := by omega
    unfold sqrtPriceAtTick
    simp only [h1, h2, ↓reduceIte]
    have habs : t.natAbs = (t + 1).natAbs + 1 := by omega
    have hlt443 : (t + 1).natAbs < 443636 := by unfold MIN_TICK at hlo; omega
    rw [habs]
    exact ratioAtAbsTick_succ_lt (t + 1).natAbs hlt443
  · by_cases hz : t = 0
    · subst hz
      decide
    · -- both 0 < t < t + 1
      have h1 : 0 < t := by omega
      have h2 : 0 < t + 1 := by omega
      unfold sqrtPriceAtTick
      simp only [h1, h2, ↓reduceIte]
      have habs : (t + 1).natAbs = t.natAbs + 1 := by omega
      have hlt443 : t.natAbs < 443636 := by unfold MAX_TICK at hhi; omega
      have hdec := ratioAtAbsTick_succ_lt t.natAbs hlt443
      have hwd1 := sqrt_price_at_tick_well_defined (t + 1)
      have hwd0 := sqrt_price_at_tick_well_defined t
      rw [habs] at hwd1 ⊢
      exact inv_strictAnti (ratioAtAbsTick (t.natAbs + 1)) (ratioAtAbsTick t.natAbs)
        hwd1.1 hdec hwd0.2.1

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have haux : ∀ (d : Nat) (t t' : Int), (t' - t).toNat = d →
      MIN_TICK ≤ t → t < t' → t' ≤ MAX_TICK →
      sqrtPriceAtTick t < sqrtPriceAtTick t' := by
    intro d
    induction d with
    | zero => intro t t' hd _ hlt _; omega
    | succ m ih =>
      intro t t' hd hlo hlt hhi
      by_cases hm : m = 0
      · have ht' : t' = t + 1 := by omega
        subst ht'
        exact sqrtPriceAtTick_step t hlo (by omega)
      · have hstep := sqrtPriceAtTick_step t hlo (by omega)
        have hrest := ih (t + 1) t' (by omega) (by omega) (by omega) hhi
        exact Nat.lt_trans hstep hrest
  exact haux (t' - t).toNat t t' rfl hlo hlt hhi
