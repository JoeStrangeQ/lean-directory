import LeanGuard

namespace LeanGuard.CanonAux
open LeanGuard

theorem takeN_some {w : Nat} {bs a r : Bytes} (h : takeN w bs = some (a, r)) :
    a.length = w ∧ a ++ r = bs := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, List.take_append_drop _ _⟩
    simp [List.length_take]; omega
  · simp at h

theorem enc_dec (k : Bytes) : encLE k.length (decLE k) = k ∧ decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [encLE, decLE]
  | cons b bs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hb : b.toNat < 256 := b.toNat_lt
    have e1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have e2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, encLE, decLE, e1, e2, ih1]
      simp
    · simp only [List.length_cons, decLE, Nat.pow_succ']
      have : decLE bs + 1 ≤ 256 ^ bs.length := ih2
      have := Nat.mul_le_mul_left 256 this
      rw [Nat.mul_add] at this
      omega

theorem readLE_some {w n : Nat} {bs r : Bytes} (h : readLE w bs = some (n, r)) :
    n < 2 ^ (8 * w) ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨a, r'⟩ := p
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl, rfl⟩ := takeN_some ht
    obtain ⟨h1, h2⟩ := enc_dec a
    subst hl
    refine ⟨?_, by rw [h1]⟩
    rw [Nat.pow_mul]; simpa using h2

theorem bsome {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp_all [bind, Option.bind]

theorem optkey_some {bs r : Bytes} {k : Option Pubkey} (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · rename_i r0
    cases ht : takeN 32 r0 with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨a, r'⟩ := p
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hl, rfl⟩ := takeN_some ht
      simp [hl]
  · simp at h

theorem done_some {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) : r = [] ∧ a = b := by
  unfold done at h
  split at h <;> simp_all

end LeanGuard.CanonAux

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k <;> simp only [decodeOp] at h
  case escrow =>
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      unfold decodeEsc at he
      split at he
      all_goals (try simp at he)
      all_goals (repeat (first
        | (have hb := LeanGuard.CanonAux.bsome he
           clear he
           obtain ⟨⟨_, _⟩, hx, he⟩ := hb
           dsimp only at he
           first
             | (obtain ⟨_, rfl⟩ := LeanGuard.CanonAux.readLE_some hx)
             | (obtain ⟨hl, rfl⟩ := LeanGuard.CanonAux.takeN_some hx; try subst hl)
             | (rcases LeanGuard.CanonAux.optkey_some hx with ⟨rfl, rfl⟩ | ⟨_, rfl, _, rfl⟩))
        | (obtain ⟨rfl, rfl⟩ := LeanGuard.CanonAux.done_some he)))
      all_goals (try subst he)
      all_goals (simp_all [Op.kind, Op.WellFormed, encodeOp])
  case memo =>
    simp only [Option.some.injEq] at h
    subst h
    simp [Op.kind, Op.WellFormed, encodeOp]
  all_goals first
    | (unfold decodeSystem at h) | (unfold decodeToken at h) | (unfold decodeComputeBudget at h)
    | (unfold decodeAta at h)
  all_goals (split at h)
  all_goals (try simp at h)
  all_goals (revert h; intro he)
  all_goals (repeat (first
        | (have hb := LeanGuard.CanonAux.bsome he
           clear he
           obtain ⟨⟨_, _⟩, hx, he⟩ := hb
           dsimp only at he
           first
             | (obtain ⟨_, rfl⟩ := LeanGuard.CanonAux.readLE_some hx)
             | (obtain ⟨hl, rfl⟩ := LeanGuard.CanonAux.takeN_some hx; try subst hl)
             | (rcases LeanGuard.CanonAux.optkey_some hx with ⟨rfl, rfl⟩ | ⟨_, rfl, _, rfl⟩))
        | (obtain ⟨rfl, rfl⟩ := LeanGuard.CanonAux.done_some he)))
  all_goals (try obtain ⟨rfl, rfl⟩ := LeanGuard.CanonAux.done_some he)
  all_goals (try subst he)
  all_goals (simp_all [Op.kind, Op.WellFormed, encodeOp])
