import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
private theorem pure_err_or_ok {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    (s s' : SvmState) (code : UInt64)
    (h : (m >>= f) s = .err code s') :
    (∃ s1, m s = .err code s1) ∨ (∃ a s1, m s = .ok a s1 ∧ f a s1 = .err code s') := by
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | err c s1 =>
    rw [hm] at h; cases h; exact Or.inl ⟨s', rfl⟩
  | ok a s1 =>
    rw [hm] at h; exact Or.inr ⟨a, s1, rfl, h⟩

open LeanSVM LeanSVM.Verify in
private theorem nextCursor_never_err (q : AccountView) (s s' : SvmState) (e : UInt64)
    (h : AccountView.nextCursor q s = .err e s') : False := by
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h <;> cases h

open LeanSVM LeanSVM.Verify in
private theorem nextCursor_preserves_state (q r : AccountView) (s s' : SvmState)
    (h : AccountView.nextCursor q s = .ok r s') : s' = s := by
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h <;> cases h <;> rfl

open LeanSVM LeanSVM.Verify in
private theorem skipAccounts_never_err (k : UInt64) (p : Ptr) (s s' : SvmState) (e : UInt64)
    (h : Input.skipAccounts p k s = .err e s') : False := by
  have haux : ∀ (n : Nat) (k : UInt64) (p : Ptr) (st0 st1 : SvmState) (e0 : UInt64),
      k.toNat = n → Input.skipAccounts p k st0 = SvmStep.err e0 st1 → False := by
    intro n
    induction n with
    | zero =>
      intro k p st0 st1 e0 hk he
      have hk0 : k = 0 := by rw [← @UInt64.ofNat_toNat k, hk]; rfl
      unfold Input.skipAccounts at he
      simp only [hk0, ↓reduceDIte] at he
      cases he
    | succ m ih =>
      intro k p st0 st1 e0 hk he
      have hkne : k ≠ 0 := fun h0 => by subst h0; simp at hk
      unfold Input.skipAccounts at he
      simp only [hkne, ↓reduceDIte] at he
      rcases pure_err_or_ok _ _ _ _ _ he with ⟨_, hne⟩ | ⟨q', st', _, hm'⟩
      · exact nextCursor_never_err p st0 _ e0 hne
      · have hsub : (k - 1).toNat = m := by
          have h1le : (1 : UInt64) ≤ k := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ k.toNat; omega)
          rw [UInt64.toNat_sub_of_le k 1 h1le]
          change k.toNat - 1 = m; omega
        exact ih (k - 1) q' st' st1 e0 hsub hm'
  exact haux k.toNat k p s s' e rfl h

open LeanSVM LeanSVM.Verify in
private theorem skipAccounts_preserves_state (k : UInt64) (p r : Ptr) (s s' : SvmState)
    (h : Input.skipAccounts p k s = .ok r s') : s' = s := by
  have haux : ∀ (n : Nat) (k : UInt64) (p res : Ptr) (st0 st1 : SvmState),
      k.toNat = n → Input.skipAccounts p k st0 = SvmStep.ok res st1 → st1 = st0 := by
    intro n
    induction n with
    | zero =>
      intro k p res st0 st1 hk he
      have hk0 : k = 0 := by rw [← @UInt64.ofNat_toNat k, hk]; rfl
      unfold Input.skipAccounts at he
      simp only [hk0, ↓reduceDIte] at he
      cases he; rfl
    | succ m ih =>
      intro k p res st0 st1 hk he
      have hkne : k ≠ 0 := fun h0 => by subst h0; simp at hk
      unfold Input.skipAccounts at he
      simp only [hkne, ↓reduceDIte] at he
      rw [bind_ok_iff] at he; rcases he with ⟨q', st', hq, hm'⟩
      have hst' := nextCursor_preserves_state p q' st0 st' hq
      subst hst'
      have hsub : (k - 1).toNat = m := by
        have h1le : (1 : UInt64) ≤ k := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ k.toNat; omega)
        rw [UInt64.toNat_sub_of_le k 1 h1le]
        change k.toNat - 1 = m; omega
      exact ih (k - 1) q' res st' st1 hsub hm'
  exact haux k.toNat k p r s s' rfl h

open LeanSVM LeanSVM.Verify in
private theorem parse2_err_ne_zero (input : Ptr) (s s' : SvmState) (c : UInt64)
    (h : Input.parse2 input s = .err c s') : c ≠ 0 := by
  unfold Input.parse2 at h
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨n, s1, _, h⟩
  · unfold Input.numAccounts rawLoadU64 at h1; cases h1
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s2, _, h⟩
  · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨acc1, s3, _, h⟩
  · exact (nextCursor_never_err _ _ _ _ h1).elim
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨after1, s4, _, h⟩
  · exact (nextCursor_never_err _ _ _ _ h1).elim
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨after, s5, _, h⟩
  · exact (skipAccounts_never_err _ _ _ _ _ h1).elim
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, _, _, h⟩
  · unfold rawLoadU64 at h1; cases h1
  · cases h

open LeanSVM LeanSVM.Verify in
private theorem parse2_ok_spec (input : Ptr) (s s' : SvmState)
    (quota authority : AccountView) (ix : ByteSlice) (programId : Ptr)
    (h : Input.parse2 input s = .ok (quota, authority, ix, programId) s') :
    quota = Input.firstAccount input ∧ s' = s := by
  unfold Input.parse2 at h
  rw [bind_ok_iff] at h; rcases h with ⟨n, s1, h1, h⟩
  have hs1 : s1 = s := by unfold Input.numAccounts rawLoadU64 at h1; cases h1; rfl
  subst s1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h⟩
  rw [require_ok_iff] at h2; rcases h2 with ⟨_, h2eq⟩; subst s2
  rw [bind_ok_iff] at h; rcases h with ⟨acc1, s3, h3, h⟩
  have hs3 : s3 = s := nextCursor_preserves_state _ _ _ _ h3
  subst s3
  rw [bind_ok_iff] at h; rcases h with ⟨after1, s4, h4, h⟩
  have hs4 : s4 = s := nextCursor_preserves_state _ _ _ _ h4
  subst s4
  rw [bind_ok_iff] at h; rcases h with ⟨after, s5, h5, h⟩
  have hs5 : s5 = s := skipAccounts_preserves_state _ _ _ _ _ h5
  subst s5
  rw [bind_ok_iff] at h; rcases h with ⟨ixLen, s6, h6, h⟩
  have hs6 : s6 = s := by unfold rawLoadU64 at h6; cases h6; rfl
  subst s6
  cases h
  exact ⟨rfl, rfl⟩

open LeanSVM LeanSVM.Verify in
private theorem entrypoint_err_ne_zero (input : Ptr) (s s' : SvmState) (c : UInt64)
    (h : Foundra.SpendQuota.entrypoint input s = .err c s') : c ≠ 0 := by
  unfold Foundra.SpendQuota.entrypoint at h
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨cnt, s1, _, h⟩
  · unfold Input.numAccounts rawLoadU64 at h1; cases h1
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s2, _, h⟩
  · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨⟨quota, auth, ix, progId⟩, s3, _, h⟩
  · exact parse2_err_ne_zero input s2 _ c h1
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s4, _, h⟩
  · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s5, _, h⟩
  · unfold AccountView.requireNonDup rawLoadU8 SolanaM.require at h1
    simp only [Bind.bind, SolanaM.bind] at h1
    split at h1 <;> cases h1; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s6, _, h⟩
  · unfold AccountView.requireNonDup rawLoadU8 SolanaM.require at h1
    simp only [Bind.bind, SolanaM.bind] at h1
    split at h1 <;> cases h1; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s7, _, h⟩
  · unfold AccountView.requireWritable at h1
    rcases pure_err_or_ok _ _ _ _ _ h1 with ⟨_, h1'⟩ | ⟨b, _, _, hr⟩
    · unfold AccountView.isWritable rawLoadU8 at h1'
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at h1'; cases h1'
    · unfold SolanaM.require at hr; split at hr <;> cases hr; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s8, _, h⟩
  · unfold AccountView.requireSigner at h1
    rcases pure_err_or_ok _ _ _ _ _ h1 with ⟨_, h1'⟩ | ⟨b, _, _, hr⟩
    · unfold AccountView.isSigner rawLoadU8 at h1'
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at h1'; cases h1'
    · unfold SolanaM.require at hr; split at hr <;> cases hr; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s9, _, h⟩
  · unfold requireKeyEq at h1
    rcases pure_err_or_ok _ _ _ _ _ h1 with ⟨_, hp⟩ | ⟨b, _, _, hr⟩
    · have := (pubkeyEq_ok_iff (AccountView.ownerPtr quota) progId
        (decide (readPubkey s8 (AccountView.ownerPtr quota) = readPubkey s8 progId)) s8 s8).mpr ⟨rfl, rfl⟩
      rw [this] at hp; cases hp
    · unfold SolanaM.require at hr; split at hr <;> cases hr; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨sz, s10, _, h⟩
  · unfold AccountView.dataLen rawLoadU64 at h1; cases h1
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s11, _, h⟩
  · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨op, s12, _, h⟩
  · unfold loadU64 rawLoadU64 at h1; cases h1
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨first, s13, _, h⟩
  · unfold loadU64 rawLoadU64 at h1; cases h1
  rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨second, s14, _, h⟩
  · unfold loadU64 rawLoadU64 at h1; cases h1
  split at h
  · unfold Foundra.SpendQuota.initializeQuota at h
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s15, _, h⟩
    · unfold AccountView.requireSigner at h1
      rcases pure_err_or_ok _ _ _ _ _ h1 with ⟨_, h1'⟩ | ⟨b, _, _, hr⟩
      · unfold AccountView.isSigner rawLoadU8 at h1'
        simp only [Bind.bind, SolanaM.bind, Pure.pure] at h1'; cases h1'
      · unfold SolanaM.require at hr; split at hr <;> cases hr; decide
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨ver, s16, _, h⟩
    · unfold AccountView.readDataU64 rawLoadU64 at h1; cases h1
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s17, _, h⟩
    · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s18, _, h⟩
    · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s19, _, h⟩
    · unfold pubkeyCopy rawLoadU64 rawStoreU64 at h1
      simp only [Bind.bind, SolanaM.bind] at h1
      cases h1
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s20, _, h⟩
    · unfold AccountView.writeDataU64 rawStoreU64 at h1; cases h1
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s21, _, h⟩
    · unfold AccountView.writeDataU64 rawStoreU64 at h1; cases h1
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s22, _, h⟩
    · unfold AccountView.writeDataU64 rawStoreU64 at h1; cases h1
    rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s23, _, h⟩
    · unfold AccountView.writeDataU64 rawStoreU64 at h1; cases h1
    · unfold AccountView.writeDataU64 rawStoreU64 at h; cases h
  · split at h
    · unfold Foundra.SpendQuota.reserveQuota at h
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨ver, s15, _, h⟩
      · unfold AccountView.readDataU64 rawLoadU64 at h1; cases h1
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s16, _, h⟩
      · unfold SolanaM.require at h1; split at h1 <;> cases h1; decide
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s17, _, h⟩
      · unfold requireKeyEq at h1
        rcases pure_err_or_ok _ _ _ _ _ h1 with ⟨_, hp⟩ | ⟨b, _, _, hr⟩
        · have := (pubkeyEq_ok_iff (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
            (AccountView.keyPtr auth)
            (decide (readPubkey s16 (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset) =
              readPubkey s16 (AccountView.keyPtr auth))) s16 s16).mpr ⟨rfl, rfl⟩
          rw [this] at hp; cases hp
        · unfold SolanaM.require at hr; split at hr <;> cases hr; decide
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s18, _, h⟩
      · unfold AccountView.readDataU64 rawLoadU64 at h1; cases h1
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s19, _, h⟩
      · unfold AccountView.readDataU64 rawLoadU64 at h1; cases h1
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s20, _, h⟩
      · unfold AccountView.readDataU64 rawLoadU64 at h1; cases h1
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s21, _, h⟩
      · unfold AccountView.readDataU64 rawLoadU64 at h1; cases h1
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨⟨tot, fol⟩, s22, _, h⟩
      · unfold Foundra.SpendQuota.reserve at h1
        repeat (first | split at h1 | (cases h1; decide) | cases h1)
      rcases pure_err_or_ok _ _ _ _ _ h with ⟨_, h1⟩ | ⟨_, s23, _, h⟩
      · unfold AccountView.writeDataU64 rawStoreU64 at h1; cases h1
      · unfold AccountView.writeDataU64 rawStoreU64 at h; cases h
    · unfold SolanaM.fail at h; cases h; decide

open LeanSVM LeanSVM.Verify in
private theorem readU8_writeU64_outside_72 (s : SvmState) (base off v addr : UInt64)
    (hfits : base.toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72)
    (hout : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) :
    (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
  have hadd : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hspan : (base + off).toNat + 8 ≤ 2 ^ 64 := by omega
  have hnot : ¬ inSpan (base + off) 8 addr := by
    intro hin
    unfold inSpan at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  exact mem_writeU64_outside_span s (base + off) addr v hspan hnot

open LeanSVM LeanSVM.Verify in
private theorem writeDataU64_readU8_outside (quota : AccountView) (off v addr : UInt64)
    (s s' : SvmState)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72)
    (hout : addr.toNat < (AccountView.dataPtr quota).toNat ∨
            (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : AccountView.writeDataU64 quota off v s = .ok () s') :
    s'.readU8 addr = s.readU8 addr := by
  unfold AccountView.writeDataU64 rawStoreU64 at h
  injection h with _ hs
  rw [← hs, ← UInt64.add_assoc]
  exact readU8_writeU64_outside_72 s (AccountView.dataPtr quota) off v addr hfits hoff hout

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases he : entrypoint input state with
    | ok u s' =>
      rw [he] at accepted
      have hs : s' = result := congrArg Prod.snd accepted
      subst hs
      cases u
      rfl
    | err c s' =>
      rw [he] at accepted
      have hc : c = 0 := congrArg Prod.fst accepted
      exact (entrypoint_err_ne_zero input state s' c he hc).elim
  unfold entrypoint at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨cnt, s1, h1, hok⟩
  have hs1 : s1 = state := by unfold Input.numAccounts rawLoadU64 at h1; cases h1; rfl
  subst s1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, h2, hok⟩
  rw [require_ok_iff] at h2; rcases h2 with ⟨_, h2eq⟩; subst s2
  rw [bind_ok_iff] at hok; rcases hok with ⟨⟨quota, auth, ix, progId⟩, s3, h3, hok⟩
  obtain ⟨rfl, h3eq⟩ := parse2_ok_spec input state s3 quota auth ix progId h3
  subst s3
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, h4, hok⟩
  rw [require_ok_iff] at h4; rcases h4 with ⟨_, h4eq⟩; subst s4
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, h5, hok⟩
  rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨_, h5eq⟩; subst s5
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, h6, hok⟩
  rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨_, h6eq⟩; subst s6
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s7, h7, hok⟩
  rw [show AccountView.requireWritable (Input.firstAccount input) = requireWritable (Input.firstAccount input) Err.invalidAccountData from rfl,
      requireWritable_ok_iff] at h7
  rcases h7 with ⟨_, h7eq⟩; subst s7
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s8, h8, hok⟩
  rw [show AccountView.requireSigner auth = requireSigner auth Err.missingRequiredSignature from rfl,
      requireSigner_ok_iff] at h8
  rcases h8 with ⟨_, h8eq⟩; subst s8
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s9, h9, hok⟩
  rw [requireKeyEq_ok_iff] at h9; rcases h9 with ⟨_, h9eq⟩; subst s9
  rw [bind_ok_iff] at hok; rcases hok with ⟨sz, s10, h10, hok⟩
  have hs10 : s10 = state := by unfold AccountView.dataLen rawLoadU64 at h10; cases h10; rfl
  subst s10
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s11, h11, hok⟩
  rw [require_ok_iff] at h11; rcases h11 with ⟨_, h11eq⟩; subst s11
  rw [bind_ok_iff] at hok; rcases hok with ⟨op, s12, h12, hok⟩
  have hs12 : s12 = state := by unfold loadU64 rawLoadU64 at h12; cases h12; rfl
  subst s12
  rw [bind_ok_iff] at hok; rcases hok with ⟨first, s13, h13, hok⟩
  have hs13 : s13 = state := by unfold loadU64 rawLoadU64 at h13; cases h13; rfl
  subst s13
  rw [bind_ok_iff] at hok; rcases hok with ⟨sec, s14, h14, hok⟩
  have hs14 : s14 = state := by unfold loadU64 rawLoadU64 at h14; cases h14; rfl
  subst s14
  let base := AccountView.dataPtr (Input.firstAccount input)
  have hstep : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 72 →
      (st.writeU64 (base + off) v).readU8 addr = st.readU8 addr :=
    fun st off v hoff => readU8_writeU64_outside_72 st base off v addr fits hoff outside
  split at hok
  · -- initializeQuota
    unfold initializeQuota at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s15, h15, hok⟩
    rw [show AccountView.requireSigner (Input.firstAccount input) = requireSigner (Input.firstAccount input) Err.missingRequiredSignature from rfl,
        requireSigner_ok_iff] at h15
    rcases h15 with ⟨_, h15eq⟩; subst s15
    rw [bind_ok_iff] at hok; rcases hok with ⟨ver, s16, h16, hok⟩
    have hs16 : s16 = state := by unfold AccountView.readDataU64 rawLoadU64 at h16; cases h16; rfl
    subst s16
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s17, h17, hok⟩
    rw [require_ok_iff] at h17; rcases h17 with ⟨_, h17eq⟩; subst s17
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s18, h18, hok⟩
    rw [require_ok_iff] at h18; rcases h18 with ⟨_, h18eq⟩; subst s18
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s19, h19, hok⟩
    have hs19 : s19.readU8 addr = state.readU8 addr := by
      have h8  : base + authorityOffset = base + 8 := rfl
      have h16 : base + authorityOffset + 8 = base + 16 := by rw [UInt64.add_assoc]; rfl
      have h24 : base + authorityOffset + 16 = base + 24 := by rw [UInt64.add_assoc]; rfl
      have h32 : base + authorityOffset + 24 = base + 32 := by rw [UInt64.add_assoc]; rfl
      unfold pubkeyCopy at h19
      rw [bind_ok_iff] at h19; rcases h19 with ⟨w0, t1, ht1, h19⟩
      have : t1 = state := by unfold rawLoadU64 at ht1; cases ht1; rfl
      subst t1
      rw [bind_ok_iff] at h19; rcases h19 with ⟨_, t2, ht2, h19⟩
      have ht2r : t2.readU8 addr = state.readU8 addr := by
        unfold rawStoreU64 at ht2; cases ht2; exact hstep state 8 w0 (by decide)
      rw [bind_ok_iff] at h19; rcases h19 with ⟨w1, t3, ht3, h19⟩
      have : t3 = t2 := by unfold rawLoadU64 at ht3; cases ht3; rfl
      subst t3
      rw [bind_ok_iff] at h19; rcases h19 with ⟨_, t4, ht4, h19⟩
      have ht4r : t4.readU8 addr = t2.readU8 addr := by
        unfold rawStoreU64 at ht4; cases ht4
        change (t2.writeU64 (base + authorityOffset + 8) w1).readU8 addr = t2.readU8 addr
        rw [h16]; exact hstep t2 16 w1 (by decide)
      rw [bind_ok_iff] at h19; rcases h19 with ⟨w2, t5, ht5, h19⟩
      have : t5 = t4 := by unfold rawLoadU64 at ht5; cases ht5; rfl
      subst t5
      rw [bind_ok_iff] at h19; rcases h19 with ⟨_, t6, ht6, h19⟩
      have ht6r : t6.readU8 addr = t4.readU8 addr := by
        unfold rawStoreU64 at ht6; cases ht6
        change (t4.writeU64 (base + authorityOffset + 16) w2).readU8 addr = t4.readU8 addr
        rw [h24]; exact hstep t4 24 w2 (by decide)
      rw [bind_ok_iff] at h19; rcases h19 with ⟨w3, t7, ht7, h19⟩
      have : t7 = t6 := by unfold rawLoadU64 at ht7; cases ht7; rfl
      subst t7
      have ht8r : s19.readU8 addr = t6.readU8 addr := by
        unfold rawStoreU64 at h19; cases h19
        change (t6.writeU64 (base + authorityOffset + 24) w3).readU8 addr = t6.readU8 addr
        rw [h32]; exact hstep t6 32 w3 (by decide)
      rw [ht8r, ht6r, ht4r, ht2r]
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s20, h20, hok⟩
    have hs20 := writeDataU64_readU8_outside _ budgetOffset first addr s19 s20 fits (by decide) outside h20
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s21, h21, hok⟩
    have hs21 := writeDataU64_readU8_outside _ perRequestOffset sec addr s20 s21 fits (by decide) outside h21
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s22, h22, hok⟩
    have hs22 := writeDataU64_readU8_outside _ reservedOffset 0 addr s21 s22 fits (by decide) outside h22
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s23, h23, hok⟩
    have hs23 := writeDataU64_readU8_outside _ sequenceOffset 1 addr s22 s23 fits (by decide) outside h23
    have hres := writeDataU64_readU8_outside _ 0 1 addr s23 result fits (by decide) outside hok
    rw [hres, hs23, hs22, hs21, hs20, hs19]
  · split at hok
    · -- reserveQuota
      unfold reserveQuota at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨ver, s15, h15, hok⟩
      have hs15 : s15 = state := by unfold AccountView.readDataU64 rawLoadU64 at h15; cases h15; rfl
      subst s15
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s16, h16, hok⟩
      rw [require_ok_iff] at h16; rcases h16 with ⟨_, h16eq⟩; subst s16
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s17, h17, hok⟩
      rw [requireKeyEq_ok_iff] at h17; rcases h17 with ⟨_, h17eq⟩; subst s17
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s18, h18, hok⟩
      have hs18 : s18 = state := by unfold AccountView.readDataU64 rawLoadU64 at h18; cases h18; rfl
      subst s18
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s19, h19, hok⟩
      have hs19 : s19 = state := by unfold AccountView.readDataU64 rawLoadU64 at h19; cases h19; rfl
      subst s19
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s20, h20, hok⟩
      have hs20 : s20 = state := by unfold AccountView.readDataU64 rawLoadU64 at h20; cases h20; rfl
      subst s20
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s21, h21, hok⟩
      have hs21 : s21 = state := by unfold AccountView.readDataU64 rawLoadU64 at h21; cases h21; rfl
      subst s21
      rw [bind_ok_iff] at hok; rcases hok with ⟨⟨tot, fol⟩, s22, h22, hok⟩
      have hs22 : s22 = state := (successfulReservation _ _ _ _ _ _ _ _ _ _ h22).2.2.2.2.2.2.2
      subst s22
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s23, h23, hok⟩
      have hs23 := writeDataU64_readU8_outside _ reservedOffset tot addr state s23 fits (by decide) outside h23
      have hres := writeDataU64_readU8_outside _ sequenceOffset fol addr s23 result fits (by decide) outside hok
      rw [hres, hs23]
    · unfold SolanaM.fail at hok; cases hok
