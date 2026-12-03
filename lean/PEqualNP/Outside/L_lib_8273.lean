import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8273_aux

def pred (flip : Bool) (k : Nat) : Bool :=
  (((k / 3) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (0 + 2) % 3) && (((k / 27) % 3) != (0 + 0) % 3) && (((k / 243) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + (if flip then 1 else 0)) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 243) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 9) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 27) % 3) + 0) % 3) && (((k / 243) % 3) != (((k / 27) % 3) + 0) % 3)

def cnt (flip : Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if pred flip s then 1 else 0) + cnt flip (s + 1) n

theorem range_prime_len (flip : Bool) (s n : Nat) :
    ((List.range' s n).filter (pred flip)).length = cnt flip s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons, cnt]
    cases pred flip s
    · simpa using ih (s + 1)
    · simp only [↓reduceIte, List.length_cons, ih (s + 1), Nat.add_comm]

theorem range_len (flip : Bool) (n : Nat) :
    ((List.range n).filter (pred flip)).length = cnt flip 0 n := by
  rw [List.range_eq_range', range_prime_len]

theorem cnt_add (flip : Bool) (s a b : Nat) :
    cnt flip s (a + b) = cnt flip s a + cnt flip (s + a) b := by
  induction a generalizing s with
  | zero => simp [cnt]
  | succ a ih =>
    rw [Nat.succ_add, cnt, cnt, ih (s + 1)]
    have hs : s + 1 + a = s + (a + 1) := by omega
    rw [hs, Nat.add_assoc]

def cntBlocks (flip : Bool) : Nat → Nat
  | 0 => 0
  | q + 1 => cntBlocks flip q + cnt flip (27 * q) 27

theorem cnt_27 (flip : Bool) (q : Nat) : cnt flip 0 (27 * q) = cntBlocks flip q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, cnt_add, Nat.zero_add, ih, cntBlocks]

theorem cf_0 : cnt false (27 * 0) 27 = 0 := by decide +kernel
theorem cf_1 : cnt false (27 * 1) 27 = 1 := by decide +kernel
theorem cf_2 : cnt false (27 * 2) 27 = 1 := by decide +kernel
theorem cf_3 : cnt false (27 * 3) 27 = 0 := by decide +kernel
theorem cf_4 : cnt false (27 * 4) 27 = 0 := by decide +kernel
theorem cf_5 : cnt false (27 * 5) 27 = 4 := by decide +kernel
theorem cf_6 : cnt false (27 * 6) 27 = 0 := by decide +kernel
theorem cf_7 : cnt false (27 * 7) 27 = 0 := by decide +kernel
theorem cf_8 : cnt false (27 * 8) 27 = 0 := by decide +kernel
theorem cf_9 : cnt false (27 * 9) 27 = 0 := by decide +kernel
theorem cf_10 : cnt false (27 * 10) 27 = 0 := by decide +kernel
theorem cf_11 : cnt false (27 * 11) 27 = 0 := by decide +kernel
theorem cf_12 : cnt false (27 * 12) 27 = 0 := by decide +kernel
theorem cf_13 : cnt false (27 * 13) 27 = 0 := by decide +kernel
theorem cf_14 : cnt false (27 * 14) 27 = 0 := by decide +kernel
theorem cf_15 : cnt false (27 * 15) 27 = 0 := by decide +kernel
theorem cf_16 : cnt false (27 * 16) 27 = 0 := by decide +kernel
theorem cf_17 : cnt false (27 * 17) 27 = 0 := by decide +kernel
theorem cf_18 : cnt false (27 * 18) 27 = 0 := by decide +kernel
theorem cf_19 : cnt false (27 * 19) 27 = 1 := by decide +kernel
theorem cf_20 : cnt false (27 * 20) 27 = 0 := by decide +kernel
theorem cf_21 : cnt false (27 * 21) 27 = 0 := by decide +kernel
theorem cf_22 : cnt false (27 * 22) 27 = 0 := by decide +kernel
theorem cf_23 : cnt false (27 * 23) 27 = 0 := by decide +kernel
theorem cf_24 : cnt false (27 * 24) 27 = 0 := by decide +kernel
theorem cf_25 : cnt false (27 * 25) 27 = 0 := by decide +kernel
theorem cf_26 : cnt false (27 * 26) 27 = 0 := by decide +kernel
theorem ct_0 : cnt true (27 * 0) 27 = 0 := by decide +kernel
theorem ct_1 : cnt true (27 * 1) 27 = 0 := by decide +kernel
theorem ct_2 : cnt true (27 * 2) 27 = 1 := by decide +kernel
theorem ct_3 : cnt true (27 * 3) 27 = 0 := by decide +kernel
theorem ct_4 : cnt true (27 * 4) 27 = 0 := by decide +kernel
theorem ct_5 : cnt true (27 * 5) 27 = 2 := by decide +kernel
theorem ct_6 : cnt true (27 * 6) 27 = 0 := by decide +kernel
theorem ct_7 : cnt true (27 * 7) 27 = 1 := by decide +kernel
theorem ct_8 : cnt true (27 * 8) 27 = 0 := by decide +kernel
theorem ct_9 : cnt true (27 * 9) 27 = 0 := by decide +kernel
theorem ct_10 : cnt true (27 * 10) 27 = 0 := by decide +kernel
theorem ct_11 : cnt true (27 * 11) 27 = 0 := by decide +kernel
theorem ct_12 : cnt true (27 * 12) 27 = 0 := by decide +kernel
theorem ct_13 : cnt true (27 * 13) 27 = 0 := by decide +kernel
theorem ct_14 : cnt true (27 * 14) 27 = 0 := by decide +kernel
theorem ct_15 : cnt true (27 * 15) 27 = 0 := by decide +kernel
theorem ct_16 : cnt true (27 * 16) 27 = 0 := by decide +kernel
theorem ct_17 : cnt true (27 * 17) 27 = 0 := by decide +kernel
theorem ct_18 : cnt true (27 * 18) 27 = 0 := by decide +kernel
theorem ct_19 : cnt true (27 * 19) 27 = 0 := by decide +kernel
theorem ct_20 : cnt true (27 * 20) 27 = 0 := by decide +kernel
theorem ct_21 : cnt true (27 * 21) 27 = 0 := by decide +kernel
theorem ct_22 : cnt true (27 * 22) 27 = 0 := by decide +kernel
theorem ct_23 : cnt true (27 * 23) 27 = 0 := by decide +kernel
theorem ct_24 : cnt true (27 * 24) 27 = 0 := by decide +kernel
theorem ct_25 : cnt true (27 * 25) 27 = 0 := by decide +kernel
theorem ct_26 : cnt true (27 * 26) 27 = 0 := by decide +kernel

theorem val_false : cnt false 0 729 = 7 := by
  change cnt false 0 (27 * 27) = 7
  rw [cnt_27]
  simp only [cntBlocks, cf_0, cf_1, cf_2, cf_3, cf_4, cf_5, cf_6, cf_7, cf_8, cf_9, cf_10, cf_11, cf_12, cf_13, cf_14, cf_15, cf_16, cf_17, cf_18, cf_19, cf_20, cf_21, cf_22, cf_23, cf_24, cf_25, cf_26]

theorem val_true : cnt true 0 729 = 4 := by
  change cnt true 0 (27 * 27) = 4
  rw [cnt_27]
  simp only [cntBlocks, ct_0, ct_1, ct_2, ct_3, ct_4, ct_5, ct_6, ct_7, ct_8, ct_9, ct_10, ct_11, ct_12, ct_13, ct_14, ct_15, ct_16, ct_17, ct_18, ct_19, ct_20, ct_21, ct_22, ct_23, ct_24, ct_25, ct_26]

end PEqualNP.Outside.L_lib_8273_aux

theorem PEqualNP.Outside.L_lib_8273 : (let ways := fun (flip : Bool) (_ : Unit) => ((List.range 729).filter (fun k => (((k / 3) % 3) != (0 + 2) % 3) && (((k / 9) % 3) != (0 + 2) % 3) && (((k / 27) % 3) != (0 + 0) % 3) && (((k / 243) % 3) != (0 + 1) % 3) && (((k / 3) % 3) != (((k / 1) % 3) + 1) % 3) && (((k / 9) % 3) != (((k / 1) % 3) + 2) % 3) && (((k / 27) % 3) != (((k / 1) % 3) + (if flip then 1 else 0)) % 3) && (((k / 9) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 3) % 3) + 2) % 3) && (((k / 243) % 3) != (((k / 3) % 3) + 1) % 3) && (((k / 81) % 3) != (((k / 9) % 3) + 2) % 3) && (((k / 81) % 3) != (((k / 27) % 3) + 0) % 3) && (((k / 243) % 3) != (((k / 27) % 3) + 0) % 3))).length; ways false () = 7 ∧ ways true () = 4) := by
  refine ⟨?_, ?_⟩
  · exact (PEqualNP.Outside.L_lib_8273_aux.range_len false 729).trans PEqualNP.Outside.L_lib_8273_aux.val_false
  · exact (PEqualNP.Outside.L_lib_8273_aux.range_len true 729).trans PEqualNP.Outside.L_lib_8273_aux.val_true
