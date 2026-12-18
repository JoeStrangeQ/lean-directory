import LeanGuard

open LeanGuard in
theorem LeanGuard.decCompact_inv (bs r : Bytes) (n : Nat) (h : decCompact bs = some (n, r)) :
    bs = encCompact n ++ r := by
  match bs with
  | [] => simp [decCompact] at h
  | b0 :: t =>
    have h0 := b0.toNat_lt
    by_cases c0 : b0 < 0x80
    · simp [decCompact, c0] at h
      obtain ⟨rfl, rfl⟩ := h
      have : b0.toNat < 128 := c0
      simp [encCompact, this]
    · have c0' : ¬ b0.toNat < 128 := c0
      match t with
      | [] => simp [decCompact, c0] at h
      | b1 :: t =>
        have h1 := b1.toNat_lt
        by_cases c1 : b1 < 0x80
        · have c1' : b1.toNat < 128 := c1
          by_cases z : b1 = 0
          · simp [decCompact, c0, c1, z] at h
          · have z' : b1.toNat ≠ 0 := fun e => z (UInt8.toNat_inj.mp (by simpa using e))
            simp [decCompact, c0, c1, z] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [encCompact]
            rw [if_neg (by omega), if_pos (by omega)]
            simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
            constructor
            · symm; apply UInt8.toNat_inj.mp; simp; omega
            · symm; apply UInt8.toNat_inj.mp; simp; omega
        · have c1' : ¬ b1.toNat < 128 := c1
          match t with
          | [] => simp [decCompact, c0, c1] at h
          | b2 :: t =>
            have h2 := b2.toNat_lt
            by_cases z : b2 = 0 ∨ b2 > 3
            · simp [decCompact, c0, c1, z] at h
            · have z' : b2.toNat ≠ 0 ∧ b2.toNat ≤ 3 := by
                constructor
                · intro e; exact z (Or.inl (UInt8.toNat_inj.mp (by simpa using e)))
                · have : ¬ b2 > 3 := fun q => z (Or.inr q)
                  have : ¬ (3 : Nat) < b2.toNat := this
                  omega
              simp only [decCompact, c0, c1, z, if_false, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [encCompact]
              rw [if_neg (by omega), if_neg (by omega)]
              simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · symm; apply UInt8.toNat_inj.mp; simp; omega
              · symm; apply UInt8.toNat_inj.mp; simp; omega
              · symm; apply UInt8.toNat_inj.mp; simp; omega

open LeanGuard in
theorem LeanGuard.takeN_inv (w : Nat) (bs k r : Bytes) (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  · simp at h

open LeanGuard in
theorem LeanGuard.readLE1_inv (bs r : Bytes) (n : Nat) (h : readLE 1 bs = some (n, r)) :
    bs = [UInt8.ofNat n] ++ r := by
  unfold readLE at h
  cases hk : takeN 1 bs with
  | none => simp [hk] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [hk] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, hl⟩ := LeanGuard.takeN_inv _ _ _ _ hk
    match k, hl with
    | [a], _ => simp [decLE]

open LeanGuard in
theorem LeanGuard.readKeys_inv (n : Nat) (bs r : Bytes) (ks : List Pubkey)
    (h : readKeys n bs = some (ks, r)) : bs = ks.flatten ++ r := by
  induction n generalizing bs ks with
  | zero => simp [readKeys] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ n ih =>
    simp only [readKeys, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, r1⟩, h1, ⟨ks', r2⟩, h2, h3⟩ := h
    simp at h3; obtain ⟨rfl, rfl⟩ := h3
    dsimp only at *
    rw [(LeanGuard.takeN_inv _ _ _ _ h1).1, ih _ _ h2]; simp

def LeanGuard.encIx (ix : LeanGuard.CIx) : LeanGuard.Bytes :=
  [UInt8.ofNat ix.progIdx] ++ LeanGuard.encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat
    ++ LeanGuard.encCompact ix.data.length ++ ix.data

open LeanGuard in
theorem LeanGuard.readIx_inv (bs r : Bytes) (ix : CIx)
    (h : readIx bs = some (ix, r)) : bs = encIx ix ++ r := by
  simp only [readIx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, r1⟩, h1, ⟨na, r2⟩, h2, ⟨as, r3⟩, h3, ⟨nd, r4⟩, h4, ⟨d, r5⟩, h5, h6⟩ := h
  simp at h6; obtain ⟨rfl, rfl⟩ := h6
  dsimp only at *
  obtain ⟨e3, l3⟩ := LeanGuard.takeN_inv _ _ _ _ h3
  obtain ⟨e5, l5⟩ := LeanGuard.takeN_inv _ _ _ _ h5
  rw [LeanGuard.readLE1_inv _ _ _ h1, LeanGuard.decCompact_inv _ _ _ h2, e3,
    LeanGuard.decCompact_inv _ _ _ h4, e5]
  subst l3 l5
  simp [encIx, List.map_map, Function.comp_def]

open LeanGuard in
theorem LeanGuard.readIxs_inv (n : Nat) (bs r : Bytes) (ixs : List CIx)
    (h : readIxs n bs = some (ixs, r)) : bs = (ixs.map encIx).flatten ++ r := by
  induction n generalizing bs ixs with
  | zero => simp [readIxs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ n ih =>
    simp only [readIxs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, r1⟩, h1, ⟨ks', r2⟩, h2, h3⟩ := h
    simp at h3; obtain ⟨rfl, rfl⟩ := h3
    dsimp only at *
    rw [LeanGuard.readIx_inv _ _ _ h1, ih _ _ h2]; simp

def LeanGuard.encBody (hd : LeanGuard.Header) (keys : List LeanGuard.Pubkey) (bh : LeanGuard.Bytes)
    (ixs : List LeanGuard.CIx) : LeanGuard.Bytes :=
  [UInt8.ofNat hd.numSig, UInt8.ofNat hd.numROSigned, UInt8.ofNat hd.numROUnsigned]
    ++ LeanGuard.encCompact keys.length ++ keys.flatten ++ bh
    ++ LeanGuard.encCompact ixs.length ++ (ixs.map LeanGuard.encIx).flatten

open LeanGuard in
theorem LeanGuard.readKeys_length (n : Nat) (bs r : Bytes) (ks : List Pubkey)
    (h : readKeys n bs = some (ks, r)) : ks.length = n := by
  induction n generalizing bs ks with
  | zero => simp [readKeys] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ n ih =>
    simp only [readKeys, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, r1⟩, h1, ⟨ks', r2⟩, h2, h3⟩ := h
    simp at h3; obtain ⟨rfl, rfl⟩ := h3
    dsimp only at *
    simp [ih _ _ h2]

open LeanGuard in
theorem LeanGuard.readIxs_length (n : Nat) (bs r : Bytes) (ixs : List CIx)
    (h : readIxs n bs = some (ixs, r)) : ixs.length = n := by
  induction n generalizing bs ixs with
  | zero => simp [readIxs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ n ih =>
    simp only [readIxs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, r1⟩, h1, ⟨ks', r2⟩, h2, h3⟩ := h
    simp at h3; obtain ⟨rfl, rfl⟩ := h3
    dsimp only at *
    simp [ih _ _ h2]

open LeanGuard in
theorem LeanGuard.decodeBody_inv (bs : Bytes) (hd : Header) (keys : List Pubkey) (bh : Bytes)
    (ixs : List CIx) (r : Bytes) (h : decodeBody bs = some (hd, keys, bh, ixs, r)) :
    bs = encBody hd keys bh ixs ++ r := by
  simp only [decodeBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s, r1⟩, h1, ⟨ros, r2⟩, h2, ⟨rou, r3⟩, h3, ⟨nk, r4⟩, h4, ⟨ks, r5⟩, h5,
    ⟨b, r6⟩, h6, ⟨ni, r7⟩, h7, ⟨is, r8⟩, h8, h9⟩ := h
  simp at h9; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h9
  dsimp only at *
  have lk := LeanGuard.readKeys_length _ _ _ _ h5
  have li := LeanGuard.readIxs_length _ _ _ _ h8
  rw [LeanGuard.readLE1_inv _ _ _ h1, LeanGuard.readLE1_inv _ _ _ h2, LeanGuard.readLE1_inv _ _ _ h3,
    LeanGuard.decCompact_inv _ _ _ h4, LeanGuard.readKeys_inv _ _ _ _ h5,
    (LeanGuard.takeN_inv _ _ _ _ h6).1, LeanGuard.decCompact_inv _ _ _ h7,
    LeanGuard.readIxs_inv _ _ _ _ h8]
  subst lk li
  simp [encBody]

def LeanGuard.encMsg (m : LeanGuard.Msg) : LeanGuard.Bytes :=
  (if m.versioned then [0x80] else []) ++ LeanGuard.encBody m.header m.keys m.blockhash m.ixs
    ++ (if m.versioned then [0] else [])

open LeanGuard in
theorem LeanGuard.decodeMessage_inv (bs : Bytes) (m : Msg) (h : decodeMessage bs = .ok m) :
    bs = encMsg m := by
  match bs with
  | [] => simp [decodeMessage, bind, Except.bind] at h
  | b0 :: r =>
    by_cases c0 : b0 < 0x80
    · cases hb : decodeBody (b0 :: r) with
      | none => simp [decodeMessage, c0, hb, bind, Except.bind, pure, Except.pure, need] at h
      | some q =>
        obtain ⟨hd, ks, bh, ixs, t⟩ := q
        simp [decodeMessage, c0, hb, bind, Except.bind, pure, Except.pure, need] at h
        split at h
        · rename_i ht
          subst ht; cases h
          rw [LeanGuard.decodeBody_inv _ _ _ _ _ _ hb]; simp [encMsg]
        · simp at h
    · by_cases c1 : b0 = 0x80
      · subst c1
        cases hb : decodeBody r with
        | none => simp [decodeMessage, hb, bind, Except.bind, pure, Except.pure, need] at h
        | some q =>
          obtain ⟨hd, ks, bh, ixs, t⟩ := q
          rcases ht : decCompact t with _ | ⟨_ | n, _ | ⟨x, y⟩⟩ <;>
            simp [decodeMessage, hb, bind, Except.bind, pure, Except.pure, need, lookupsTail, ht] at h
          subst h
          rw [LeanGuard.decodeBody_inv _ _ _ _ _ _ hb, LeanGuard.decCompact_inv _ _ _ ht]
          simp [encMsg, encCompact]
      · simp [decodeMessage, c0, c1, bind, Except.bind] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  have key : ∀ x : Bytes, decodeTx x = .ok m → ∃ sigs : Bytes,
      sigs.length = 64 * m.header.numSig ∧ x = encCompact m.header.numSig ++ sigs ++ encMsg m := by
    intro x hx
    cases hc : decCompact x with
    | none => simp [decodeTx, hc, need, bind, Except.bind] at hx
    | some q =>
      obtain ⟨ns, r⟩ := q
      cases ht : takeN (64 * ns) r with
      | none => simp [decodeTx, hc, ht, need, bind, Except.bind] at hx
      | some q2 =>
        obtain ⟨sg, r2⟩ := q2
        cases hm : decodeMessage r2 with
        | error e => simp [decodeTx, hc, ht, hm, need, bind, Except.bind] at hx
        | ok m2 =>
          simp [decodeTx, hc, ht, hm, need, bind, Except.bind, pure, Except.pure] at hx
          split at hx
          · rename_i hn
            cases hx
            obtain ⟨e, l⟩ := LeanGuard.takeN_inv _ _ _ _ ht
            refine ⟨sg, by rw [l, hn], ?_⟩
            rw [LeanGuard.decCompact_inv _ _ _ hc, e, LeanGuard.decodeMessage_inv _ _ hm, hn]
            simp
          · simp at hx
  obtain ⟨s1, l1, e1⟩ := key b h
  obtain ⟨s2, l2, e2⟩ := key b' h'
  exact ⟨s1, s2, encMsg m, l1, l2, e1, e2⟩
