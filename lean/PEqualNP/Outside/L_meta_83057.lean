import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83057_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let a := (((w &&& 4294967295) ^^^ seed) * 2654435761) &&& 4294967295
  let b := ((((w >>> 32) &&& 4294967295) ^^^ (seed ^^^ 2246822519)) * 2246822519) &&& 4294967295
  let x := ((a ^^^ (a >>> 15)) + (b ^^^ (b >>> 17))) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def dom_x0_1 : Nat := 0xaaaaaaaaaaaaaaaa
def roots_x0_1 : List Nat := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def goal_x0_1 : Nat := 0xaaa8888888888880
def dom_x2_0 : Nat := 0xf0f0f0f0f0f0f0f
def roots_x2_0 : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def goal_x2_0 : Nat := 0xa08080808080800
def dom_x3_0 : Nat := 0xff00ff00ff00ff
def roots_x3_0 : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000]
def goal_x3_0 : Nat := 0xa8008800880080
def dom_x4_1 : Nat := 0xffff0000ffff0000
def roots_x4_1 : List Nat := [0xaaaa0000aaaa0000, 0xcccc0000cccc0000, 0xf0f00000f0f00000, 0xff000000ff000000, 0xffff000000000000]
def goal_x4_1 : Nat := 0xeaa80000c8880000
def dom_x5_1 : Nat := 0xffffffff00000000
def roots_x5_1 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def goal_x5_1 : Nat := 0xeaa8c88800000000
def dom_x1_1 : Nat := 0xcccccccccccccccc
def roots_x1_1 : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def goal_x1_1 : Nat := 0xc888c888c888c880
def dom_x4_0 : Nat := 0xffff0000ffff
def roots_x4_0 : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def goal_x4_0 : Nat := 0xc8880000c880
def dom_x5_0 : Nat := 0xffffffff
def roots_x5_0 : List Nat := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]
def goal_x5_0 : Nat := 0xc888c880
def dom_x0_1_x2_0 : Nat := 0xa0a0a0a0a0a0a0a
def roots_x0_1_x2_0 : List Nat := [0x808080808080808, 0xa000a000a000a00, 0xa0a00000a0a0000, 0xa0a0a0a00000000]
def goal_x0_1_x2_0 : Nat := 0xa08080808080800
def dom_x0_1_x3_0 : Nat := 0xaa00aa00aa00aa
def roots_x0_1_x3_0 : List Nat := [0x88008800880088, 0xa000a000a000a0, 0xaa000000aa0000, 0xaa00aa00000000]
def goal_x0_1_x3_0 : Nat := 0xa8008800880080
def dom_x4_1_x5_1 : Nat := 0xffff000000000000
def roots_x4_1_x5_1 : List Nat := [0xaaaa000000000000, 0xcccc000000000000, 0xf0f0000000000000, 0xff00000000000000]
def goal_x4_1_x5_1 : Nat := 0xeaa8000000000000
def dom_63 : Nat := 0xffffffffffffffff
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def goal_63 : Nat := 0xeaa8c888c888c880

namespace S_x0_1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (3, 35), (5, 7), (9, 11), (13, 15), (17, 19), (21, 23), (21, 53), (25, 27), (25, 57), (29, 31), (29, 61), (33, 35), (37, 39), (37, 53), (41, 43), (41, 57), (45, 47), (45, 61), (49, 51), (49, 53), (49, 57), (3, 53), (3, 57), (29, 7), (29, 11), (29, 19), (29, 35), (29, 53), (29, 57), (45, 7), (45, 11), (45, 19), (45, 35), (45, 53), (45, 57), (49, 7), (49, 11), (49, 19), (49, 35)]
def r1sG : List Nat := [3, 3, 3, 3, 5, 9, 13, 17, 21, 21, 25, 25, 29, 29, 33, 37, 37, 41, 41, 45, 45, 49, 49, 49, 3, 3, 29, 29, 29, 29, 29, 29, 45, 45, 45, 45, 45, 45, 49, 49, 49, 49]
def r2sG : List Nat := [7, 11, 19, 35, 7, 11, 15, 19, 23, 53, 27, 57, 31, 61, 35, 39, 53, 43, 57, 47, 61, 51, 53, 57, 53, 57, 7, 11, 19, 35, 53, 57, 7, 11, 19, 35, 53, 57, 7, 11, 19, 35]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [49491733717767, 31899480826643, 53889444940579]
def xsM : List Nat := roots_x0_1.map (· &&& dom_x0_1)
def goalM : Nat := goal_x0_1 &&& dom_x0_1
def dictB : Nat → Nat
  | 0 => 0xaaaaaaaa00000000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa00aa00aa00aa00a0a0a0a0a0a0a0a088888888888888888888000088880000222222222222222200aa00aa00aa00aa000a000a000a000a0000aaaa0000aaaa
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3ff00ffc0003c0fce03f8003ffc1fbf7003ffc1e3c6003ffc19b3500000300000f000000000003fffcfffff03c003e1c39f3c003e0408f03f031fc07f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x238e3ffea08134d3f53f840f3cfdfbf730a28a9e3c620514559b3513cf3c2ad5ff10410201584030c3d52a0035d7561c39d30c3020408c2cb2c0ac07b
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 44 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 44 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 5
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0359f686f3b820930bb681e2fc433b50a9b85df
  | 5, 0 => 0xd0fbb178892294db600194192fc433b521817a2e208a45c51fc36f31
  | 6, 0 => 0x208a45c5
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xa8504a985450a98340a98540a9514
  | 5, 0 => 0xa765050a96525a97654600a98540a976350a976550a98755
  | 6, 0 => 0xa97655
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1 == dom_x0_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1 goalM u ys) : RunD dom_x0_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x0_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x0_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1 roots_x0_1 goal_x0_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1 goal_x0_1 := by
    have h0 : isConstB dom_x0_1 goal_x0_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_1
theorem low_x0_1 : Lower dom_x0_1 roots_x0_1 goal_x0_1 7 := S_x0_1.noCircuit

namespace S_x2_0
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (3, 35), (9, 11), (10, 11), (17, 19), (18, 19), (25, 27), (25, 57), (26, 27), (33, 35), (34, 35), (41, 43), (41, 57), (42, 43), (49, 51), (49, 57), (50, 51), (56, 57), (58, 59), (3, 57), (25, 11), (25, 19), (25, 35), (41, 11), (41, 19), (41, 35), (49, 11), (49, 19), (49, 35), (58, 11), (58, 19), (58, 35), (58, 57)]
def r1sG : List Nat := [3, 3, 3, 9, 10, 17, 18, 25, 25, 26, 33, 34, 41, 41, 42, 49, 49, 50, 56, 58, 3, 25, 25, 25, 41, 41, 41, 49, 49, 49, 58, 58, 58, 58]
def r2sG : List Nat := [11, 19, 35, 11, 11, 19, 19, 27, 57, 27, 35, 35, 43, 57, 43, 51, 57, 51, 57, 59, 57, 11, 19, 35, 11, 19, 35, 11, 19, 35, 11, 19, 35, 57]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [45093284809507, 45093687464715, 54052214999865]
def xsM : List Nat := roots_x2_0.map (· &&& dom_x2_0)
def goalM : Nat := goal_x2_0 &&& dom_x2_0
def dictB : Nat → Nat
  | 0 => 0xf0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f000000000f0f00000f0f00000f0f0000000000000f000f000f000f000c0c0c0c0c0c0c0c0c0c00000c0c00000a0a0a0a0a0a0a0a0a0a00000a0a00000a000a000a000a0008080808080808080505050505050505030303030303030300000f0f00000f0f
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3ffefffe03ff1ffe573ff0ffc003f8ef83e03f80f80003c7ec73983c01a4a573c00a024003ff1b5af038e181a0007e031880001000073c00e4a5003fe5b5a8007107c1f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3b6dfffe63ffffffff3249ffd042925fa3e22001fa1002493d73991ffeadeff0924a82e23ffffffff2925fa3e22493d73991ffeadeff00000000020015210016da05c1d
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 36 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 36 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x574273fb
  | 5, 0 => 0xc7e72df9c325958e7f98725e520abe2a4e55d40f4c16228f443e4e373124ddd12e1660f015dd2232
  | 6, 0 => 0x4e55d40f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xcb434
  | 5, 0 => 0xcb98250cb96150cb9635dcb98660cb9865ecb9866cba98660c98605cb987660c98655
  | 6, 0 => 0xcb9865
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0 == dom_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0 goalM u ys) : RunD dom_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x2_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0 goal_x2_0 := by
    have h0 : isConstB dom_x2_0 goal_x2_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x2_0
theorem low_x2_0 : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := S_x2_0.noCircuit

namespace S_x3_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (6, 7), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (3, 53), (21, 7), (21, 19), (21, 35), (37, 7), (37, 19), (37, 35), (49, 7), (49, 19), (49, 35), (54, 7), (54, 19), (54, 35), (54, 53)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 17, 18, 21, 21, 22, 33, 34, 37, 37, 38, 49, 49, 50, 52, 54, 3, 21, 21, 21, 37, 37, 37, 49, 49, 49, 54, 54, 54, 54]
def r2sG : List Nat := [7, 19, 35, 7, 7, 19, 19, 23, 53, 23, 35, 35, 39, 53, 39, 51, 53, 51, 53, 55, 53, 7, 19, 35, 7, 19, 35, 7, 19, 35, 7, 19, 35, 53]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [40695170926371, 23103454647047, 54035035129653, 23103253317395]
def xsM : List Nat := roots_x3_0.map (· &&& dom_x3_0)
def goalM : Nat := goal_x3_0 &&& dom_x3_0
def dictB : Nat → Nat
  | 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00cc000000cc000000aa00aa00aa00aa00a000a000a000a0008800880088008800550055005500550033003300330033000f000f000f000f
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3ff0ffc003f8ef83e03c7ec73983c01a4a573c00a024003ff1b5af007e031880001000073c00e4a5003fe5b5a8038138c67
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3249ffd042925fa3e22493d73991ffeadeff0924a82e23ffffffff2493d73991ffeadeff0000000002001521001b6c28c66
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 36 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 36 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x48f61384
  | 5, 0 => 0xf74e3a436bf0cd7f5b865668292d0685163031520a4687370728b20a
  | 6, 0 => 0x6bf0cd7f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xa9434
  | 5, 0 => 0xa985350a987550a975050a985150a975450a98725a987656
  | 6, 0 => 0xa98755
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf0f00000f0f0, 12)], [(0xf0f00000f0f0, 12), (0xffff0000, 16)], [(0xf0f0f0f0, 28), (0xffff0000, 16)], [(0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0 == dom_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0 goalM u ys) : RunD dom_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x3_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0 roots_x3_0 goal_x3_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0 goal_x3_0 := by
    have h0 : isConstB dom_x3_0 goal_x3_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_0
theorem low_x3_0 : Lower dom_x3_0 roots_x3_0 goal_x3_0 7 := S_x3_0.noCircuit

namespace S_x4_1
def pairsG : List (Nat × Nat) := [(17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (22, 30), (25, 27), (25, 57), (26, 27), (26, 30), (28, 30), (29, 31), (29, 61), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (29, 19), (29, 30), (29, 53), (29, 57), (49, 19), (49, 30), (54, 19), (54, 30), (54, 53), (54, 57), (58, 19), (58, 30), (58, 53), (58, 57), (60, 19), (60, 30), (60, 53), (60, 57)]
def r1sG : List Nat := [17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 29, 29, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60, 29, 29, 29, 29, 49, 49, 54, 54, 54, 54, 58, 58, 58, 58, 60, 60, 60, 60]
def r2sG : List Nat := [19, 19, 23, 53, 23, 30, 27, 57, 27, 30, 30, 31, 61, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62, 19, 30, 53, 57, 19, 30, 19, 30, 53, 57, 19, 30, 53, 57, 19, 30, 53, 57]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [63983137922579, 64004428477726, 59499192065555, 63983035749177]
def xsM : List Nat := roots_x4_1.map (· &&& dom_x4_1)
def goalM : Nat := goal_x4_1 &&& dom_x4_1
def dictB : Nat → Nat
  | 0 => 0xffff0000cccc0000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000c0c00000c0c00000aaaa0000aaaa0000aaaa000088880000aaaa000000000000555500005555000033330000333300000f0f00000f0f000000000000ffff0000
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x7ffe1ffe3327ffe1ffe0007f81ff01fc07879f8e1c3c07f806d0332007800c00300007e00f8cd0006000e0000006000e0007ff81ff07327807f92fccd0786071e3c30001e001fff
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x7ffffffffff66619fff08855555f89fe03334dce5e3c199e76d2f77111454c0e346eebab7f9df6eebab7f9df66618b7f088111454806206661892d0884ccb231a1c3199e6000f77
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 44 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 44 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9b236ea
  | 5, 0 => 0xf4ceb209ecf07be3e188fefba88c4b429e312cfc7906f5136005fa7b5d74e1b523865f84
  | 6, 0 => 0xe188fefb
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xa9854
  | 5, 0 => 0xca98650a986450ba98650ba9625ba986060ba86150ba98350a98605ba98766
  | 6, 0 => 0xba9865
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1 == dom_x4_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1 goalM u ys) : RunD dom_x4_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x4_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x4_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1 roots_x4_1 goal_x4_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1 goal_x4_1 := by
    have h0 : isConstB dom_x4_1 goal_x4_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_1
theorem low_x4_1 : Lower dom_x4_1 roots_x4_1 goal_x4_1 7 := S_x4_1.noCircuit

namespace S_x5_1
def pairsG : List (Nat × Nat) := [(33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (45, 35), (45, 46), (45, 53), (45, 57), (49, 35), (49, 46), (54, 35), (54, 46), (54, 53), (54, 57), (58, 35), (58, 46), (58, 53), (58, 57), (60, 35), (60, 46), (60, 53), (60, 57)]
def r1sG : List Nat := [33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 45, 45, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60, 45, 45, 45, 45, 49, 49, 54, 54, 54, 54, 58, 58, 58, 58, 60, 60, 60, 60]
def r2sG : List Nat := [35, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 47, 61, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62, 35, 46, 53, 57, 35, 46, 35, 46, 53, 57, 35, 46, 53, 57, 35, 46, 53, 57]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [63983137926691, 64004428477742, 59567911546403, 63983036801849]
def xsM : List Nat := roots_x5_1.map (· &&& dom_x5_1)
def goalM : Nat := goal_x5_1 &&& dom_x5_1
def dictB : Nat → Nat
  | 0 => 0xffffcccc00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000c0c0c0c000000000aaaaaaaa00000000aaaa888800000000aaaa0000000000005555555500000000333333330000000000ff00ff000000000000ffff00000000
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x7ffe1ffe3327ffe1ffe0007f81ff01fc07879f8e1c3c07f806d0332007800c00300007e00f8cd0006000e0000006000e0007ff81ff07327807f92fccd007e00fe03f0001e001fff
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x7ffffffffff66619fff08855555f89fe03334dce5e3c199e76d2f77111454c0e346eebab7f9df6eebab7f9df66618b7f088111454806206661892d0882aaaa07601f199e6000f77
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 44 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 44 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc4971758
  | 5, 0 => 0xdbebbbc1d998e39dd4e09412855d98c27a67d65779f61bda319273261de807da1a552ee4
  | 6, 0 => 0x79f61bda
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xa9854
  | 5, 0 => 0xb986150a986050ba98350a986450ba96250ba98650ca9865ba98766ba98606
  | 6, 0 => 0xba9865
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_1 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_1 == dom_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_1 goalM u ys) : RunD dom_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x5_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_1 roots_x5_1 goal_x5_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_1 goal_x5_1 := by
    have h0 : isConstB dom_x5_1 goal_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_1
theorem low_x5_1 : Lower dom_x5_1 roots_x5_1 goal_x5_1 7 := S_x5_1.noCircuit

namespace S_x1_1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (3, 35), (6, 7), (6, 14), (10, 11), (10, 14), (18, 19), (22, 23), (22, 30), (26, 27), (26, 30), (34, 35), (38, 39), (38, 46), (42, 43), (42, 46), (50, 51), (54, 55), (54, 62), (58, 59), (58, 62), (3, 14), (54, 7), (54, 11), (54, 14), (54, 19), (54, 35), (58, 7), (58, 11), (58, 14), (58, 19), (58, 35)]
def r1sG : List Nat := [3, 3, 3, 3, 6, 6, 10, 10, 18, 22, 22, 26, 26, 34, 38, 38, 42, 42, 50, 54, 54, 58, 58, 3, 54, 54, 54, 54, 54, 58, 58, 58, 58, 58]
def r2sG : List Nat := [7, 11, 19, 35, 7, 14, 11, 14, 19, 23, 30, 27, 30, 35, 39, 46, 43, 46, 51, 55, 62, 59, 62, 14, 7, 11, 14, 19, 35, 7, 11, 14, 19, 35]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [59387486800647]
def xsM : List Nat := roots_x1_1.map (· &&& dom_x1_1)
def goalM : Nat := goal_x1_1 &&& dom_x1_1
def dictB : Nat → Nat
  | 0 => 0xcccccccccccccc00cccccccccccc0000cccccccccc00cc00cccccccc00000000cccc0000cccc0000cc00cc00cc00cc00c0c0c0c0c0c0c0c08888888888888888
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3ff7fffc03ff7fff003ff7ff8c03ff7fe0003ff7c1f003e06318c001f18c63000080000f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3deffffee3187fff0c2d6fffcea2107fe0081087c1f040c6f39ce20a5dad6b137b2d6b5f
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 36 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 36 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x739e0eb9
  | 4, 0 => 0x9ad432da435c154b
  | 5, 0 => 0xbf4ec54c
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat
  | 3, 0 => 0xe884
  | 4, 0 => 0x644256885
  | 5, 0 => 0x46885
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1 == dom_x1_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1 goalM u ys) : RunD dom_x1_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x1_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x1_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1 roots_x1_1 goal_x1_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1 goal_x1_1 := by
    have h0 : isConstB dom_x1_1 goal_x1_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x1_1
theorem low_x1_1 : Lower dom_x1_1 roots_x1_1 goal_x1_1 6 := S_x1_1.noCircuit

namespace S_x4_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (33, 35), (34, 35), (37, 39), (38, 39), (38, 46), (41, 43), (42, 43), (42, 46), (44, 46), (45, 47), (3, 14), (38, 7), (38, 11), (38, 14), (38, 35), (42, 7), (42, 11), (42, 14), (42, 35), (45, 7), (45, 11), (45, 14), (45, 35)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 6, 9, 10, 10, 12, 13, 33, 34, 37, 38, 38, 41, 42, 42, 44, 45, 3, 38, 38, 38, 38, 42, 42, 42, 42, 45, 45, 45, 45]
def r2sG : List Nat := [7, 11, 35, 7, 7, 14, 11, 11, 14, 14, 15, 35, 35, 39, 39, 46, 43, 43, 46, 46, 47, 14, 7, 11, 14, 35, 7, 11, 14, 35, 7, 11, 14, 35]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [46193011721995]
def xsM : List Nat := roots_x4_0.map (· &&& dom_x4_0)
def goalM : Nat := goal_x4_0 &&& dom_x4_0
def dictB : Nat → Nat
  | 0 => 0xffff0000f0f00000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3ffdffe383ffdff8003fc1f07c03c3d8e63803fe6d1b73c0312c4f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3777fff3d2221ff804199bf87e21557ce7393ffffffff2eed37cdf
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 36 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 36 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x67c905b9
  | 5, 0 => 0xb34a86c3
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x56885
  | 5, 0 => 0x46885
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0 == dom_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0 goalM u ys) : RunD dom_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x4_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0 roots_x4_0 goal_x4_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0 goal_x4_0 := by
    have h0 : isConstB dom_x4_0 goal_x4_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_0
theorem low_x4_0 : Lower dom_x4_0 roots_x4_0 goal_x4_0 6 := S_x4_0.noCircuit

namespace S_x5_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (17, 19), (18, 19), (21, 23), (22, 23), (22, 30), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31), (3, 14), (22, 7), (22, 11), (22, 14), (22, 19), (26, 7), (26, 11), (26, 14), (26, 19), (29, 7), (29, 11), (29, 14), (29, 19)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 6, 9, 10, 10, 12, 13, 17, 18, 21, 22, 22, 25, 26, 26, 28, 29, 3, 22, 22, 22, 22, 26, 26, 26, 26, 29, 29, 29, 29]
def r2sG : List Nat := [7, 11, 19, 7, 7, 14, 11, 11, 14, 14, 15, 19, 19, 23, 23, 30, 27, 27, 30, 30, 31, 14, 7, 11, 14, 19, 7, 11, 14, 19, 7, 11, 14, 19]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [28600557242123]
def xsM : List Nat := roots_x5_0.map (· &&& dom_x5_0)
def goalM : Nat := goal_x5_0 &&& dom_x5_0
def dictB : Nat → Nat
  | 0 => 0xfffff0f000000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3ffdffe383ffdff8003fc1f07c03c3d8e63803fe6d1b73c0312c4f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3777fff3d2221ff804199bf87e21557ce7393ffffffff2eed37cdf
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 36 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 36 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x41581afb
  | 5, 0 => 0xb2732ce6
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x56885
  | 5, 0 => 0x46885
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_0 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_0 == dom_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_0 goalM u ys) : RunD dom_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x5_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_0 roots_x5_0 goal_x5_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_0 goal_x5_0 := by
    have h0 : isConstB dom_x5_0 goal_x5_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_0
theorem low_x5_0 : Lower dom_x5_0 roots_x5_0 goal_x5_0 6 := S_x5_0.noCircuit

namespace S_x0_1_x2_0
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (3, 35), (9, 11), (17, 19), (25, 27), (25, 57), (33, 35), (41, 43), (41, 57), (49, 51), (49, 57), (3, 57), (25, 11), (25, 19), (25, 35), (41, 11), (41, 19), (41, 35), (49, 11), (49, 19), (49, 35)]
def r1sG : List Nat := [3, 3, 3, 9, 17, 25, 25, 33, 41, 41, 49, 49, 3, 25, 25, 25, 41, 41, 41, 49, 49, 49]
def r2sG : List Nat := [11, 19, 35, 11, 19, 27, 57, 35, 43, 57, 51, 57, 57, 11, 19, 35, 11, 19, 35, 11, 19, 35]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [45093687464715, 45093284809507, 27501367200531]
def xsM : List Nat := roots_x0_1_x2_0.map (· &&& dom_x0_1_x2_0)
def goalM : Nat := goal_x0_1_x2_0 &&& dom_x0_1_x2_0
def dictB : Nat → Nat
  | 0 => 0xa0a0a0a000000000a0a00000a0a00000a080a080a080a080a000a000a000a00080808080808080808080000080800000202020202020202000000000a0a0a0a
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3f0f8038ec7007f36f07e3680010070000003feff800f07f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x249fc4125e723fffff093b693fe5bf124432001a401b603b
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 24 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 24 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4370a186546f7fe5fa1e1be255f0bf70ac75d6a
  | 5, 0 => 0x6546f7fe
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 16
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0xfa141f46834613eb1afd1a5
  | 5, 0 => 0xfa34
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x2_0 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x2_0 == dom_x0_1_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x2_0 goalM u ys) : RunD dom_x0_1_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x0_1_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x0_1_x2_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x2_0 roots_x0_1_x2_0 goal_x0_1_x2_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x2_0 goal_x0_1_x2_0 := by
    have h0 : isConstB dom_x0_1_x2_0 goal_x0_1_x2_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_1_x2_0
theorem low_x0_1_x2_0 : Lower dom_x0_1_x2_0 roots_x0_1_x2_0 goal_x0_1_x2_0 6 := S_x0_1_x2_0.noCircuit

namespace S_x0_1_x3_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (17, 19), (21, 23), (21, 53), (33, 35), (37, 39), (37, 53), (49, 51), (49, 53), (3, 53), (21, 7), (21, 19), (21, 35), (37, 7), (37, 19), (37, 35), (49, 7), (49, 19), (49, 35)]
def r1sG : List Nat := [3, 3, 3, 5, 17, 21, 21, 33, 37, 37, 49, 49, 3, 21, 21, 21, 37, 37, 37, 49, 49, 49]
def r2sG : List Nat := [7, 19, 35, 7, 19, 23, 53, 35, 39, 53, 51, 53, 53, 7, 19, 35, 7, 19, 35, 7, 19, 35]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [23103454651143, 40695170926371]
def xsM : List Nat := roots_x0_1_x3_0.map (· &&& dom_x0_1_x3_0)
def goalM : Nat := goal_x0_1_x3_0 &&& dom_x0_1_x3_0
def dictB : Nat → Nat
  | 0 => 0xaa00aa0000000000aa00a000aa00a000aa000000aa000000aa00000000000000a800a800a800a800a000a000a000a0008800880088008800880000008800000022002200220022000a000a000a000a
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3f0f803fef7838ec70380c0007f36f07e3680010070000003feff8381c97
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x249fc41b7f7b125e72001e403fffff093b693fe5bf124432001a4036c496
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 24 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 24 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xce1ea5d3c46dddf7a356007c89efe2a17831c30264fb8fd440671e4b23cde1a6
  | 5, 0 => 0xc46dddf7
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x97414097434974305097304976435974325975435987435
  | 5, 0 => 0x97434
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x3_0 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf0f00000f0f0, 12)], [(0xf0f00000f0f0, 12), (0xffff0000, 16)], [(0xf0f0f0f0, 28), (0xffff0000, 16)], [(0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x3_0 == dom_x0_1_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x3_0 goalM u ys) : RunD dom_x0_1_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x0_1_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x0_1_x3_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x3_0 roots_x0_1_x3_0 goal_x0_1_x3_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x3_0 goal_x0_1_x3_0 := by
    have h0 : isConstB dom_x0_1_x3_0 goal_x0_1_x3_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_1_x3_0
theorem low_x0_1_x3_0 : Lower dom_x0_1_x3_0 roots_x0_1_x3_0 goal_x0_1_x3_0 6 := S_x0_1_x3_0.noCircuit

namespace S_x4_1_x5_1
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (49, 62), (54, 51), (54, 53), (54, 57), (58, 51), (58, 53), (58, 57), (60, 51), (60, 53), (60, 57)]
def r1sG : List Nat := [49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60, 49, 54, 54, 54, 58, 58, 58, 60, 60, 60]
def r2sG : List Nat := [51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62, 62, 51, 53, 57, 51, 53, 57, 51, 53, 57]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [59585092008243, 59585058452277]
def xsM : List Nat := roots_x4_1_x5_1.map (· &&& dom_x4_1_x5_1)
def goalM : Nat := goal_x4_1_x5_1 &&& dom_x4_1_x5_1
def dictB : Nat → Nat
  | 0 => 0xffcc000000000000ff00000000000000fafa000000000000f0f0000000000000cccc000000000000cc00000000000000aaaa000000000000a0a000000000000055550000000000000f0f000000000000
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x3fefe83f0f8038fc7738ec7007e3680703000010070000003feff807138f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x2dbfed249fc43fffff125e72093b69001b403fe5bf124432001a402da18d
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 24 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 24 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7f1b7d2e7556aad0296a5e8f228c0b471ca6e95910630f850a9f70f6
  | 5, 0 => 0x7556aad0
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat
  | 4, 0 => 0x86514086534865325085304986535865435876535
  | 5, 0 => 0x86534
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1_x5_1 goalM u ys := by simp [cutHitH] at h
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1_x5_1 == dom_x4_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1_x5_1 goalM u ys) : RunD dom_x4_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x4_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x4_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1_x5_1 roots_x4_1_x5_1 goal_x4_1_x5_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1_x5_1 goal_x4_1_x5_1 := by
    have h0 : isConstB dom_x4_1_x5_1 goal_x4_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_1_x5_1
theorem low_x4_1_x5_1 : Lower dom_x4_1_x5_1 roots_x4_1_x5_1 goal_x4_1_x5_1 6 := S_x4_1_x5_1.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (3, 35), (5, 7), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (22, 30), (25, 27), (25, 57), (26, 27), (26, 30), (28, 30), (29, 31), (29, 61), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (3, 14), (3, 53), (3, 57), (29, 7), (29, 11), (29, 14), (29, 19), (29, 35), (29, 53), (29, 57), (45, 7), (45, 11), (45, 14), (45, 19), (45, 35), (45, 53), (45, 57), (49, 7), (49, 11), (49, 14), (49, 19), (49, 35), (54, 7), (54, 11), (54, 14), (54, 19), (54, 35), (54, 53), (54, 57), (58, 7), (58, 11), (58, 14), (58, 19), (58, 35), (58, 53), (58, 57), (60, 7), (60, 11), (60, 14), (60, 19), (60, 35), (60, 53), (60, 57)]
def r1sG : List Nat := [3, 3, 3, 3, 5, 6, 6, 9, 10, 10, 12, 13, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 29, 29, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 45, 45, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 45, 45, 45, 45, 45, 45, 45, 49, 49, 49, 49, 49, 54, 54, 54, 54, 54, 54, 54, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [7, 11, 19, 35, 7, 7, 14, 11, 11, 14, 14, 15, 19, 19, 23, 53, 23, 30, 27, 57, 27, 30, 30, 31, 61, 35, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 47, 61, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62, 14, 53, 57, 7, 11, 14, 19, 35, 53, 57, 7, 11, 14, 19, 35, 53, 57, 7, 11, 14, 19, 35, 7, 11, 14, 19, 35, 53, 57, 7, 11, 14, 19, 35, 53, 57, 7, 11, 14, 19, 35, 53, 57]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [59387486800647, 31899480564499, 53889444940579, 66182060510777, 63965958311435, 54069394868021, 64004428477710, 53889713112851, 63785466531339, 59499192061447, 64003653699342, 59585055624757, 49602629931833, 49491398169379, 59499007775502, 49491398166307, 63785466201867, 59387486800659, 31899480558355, 54000676439861, 63983035027001]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def dictB : Nat → Nat
  | 0 => 0x707070707070707050f050f050f050f05050f0f05050f0f05050505ffffffff030303030303030300ff00ff00ff00ff00ff00ff00ff000000ff00ff00f000f000ff00ff00cc00cc00ff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff000000ff000000ff00000000000000f000f000f000f000cf00cf00cf00cf00cc00cc00cc00cc0077007700ff00ff005f005f005f005f0055ffff0055ffff00550055ffffffff003f003f003f003f003300ff003300ff0033003300330033000f00ff000f00ff000f000f000f000f000c000c000c000c000a000a000a000a0000ffff0000ffff0000aaaa0000aaaa00000000ffffffff00000000aaaaaaaa
  | 1 => 0x3333333377777777333333333f3f3f3f333333333333ffff3333333333333333333333330000000033330000ffff000033330000333300003300330033003300323232323232323230303030303030302222aaaa2222aaaa2222222222222222222222220000000022220000222200001111ffff3333ffff1111ffff1111ffff111133335555ffff11111111ffffffff11111111333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0c0c0c0c0e0e0c0c0e0e0c0c0c0c0c0c0c0c0c0c0c0c00000c0c0000070707070f0f0f0f
  | 2 => 0x88880000aaaaaaaa888800008888000088808880888088807777777777777777666666666666666657575757575757575577557755775577555f555f555f555f55575557555755575555ffff7777ffff5555ffff5555ffff555577775555ffff5555777755557777555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777555555555555ffff555555555555555555554444ffffcccc55550000ffffffff55550000ffff00004444cccc4444cccc44444444ffffffff44444444cccccccc37373737373737373377337733773377333f333f333f333f3333ffff3333ffff333377773333777733333333ffffffff33333333cccccccc
  | 3 => 0xaaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa00000000aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa8888aaaa0000aaaa888800000000aaaa2222aaaa2222aaaa0000ffffffffaaaa0000ffff0000aaaa0000aaaa0000aaaa000088880000aaaa000000000000aaa8aaa8aaa8aaa8aaa80000aaa80000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa00aa88aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a08080a0a080808888ffff0000ffff8888cccc8888cccc88888888aaaaaaaa8888888888888888888888888888000088888888000000008888880088888800
  | 4 => 0xcccc0000ffffffffcccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0ccc0cc00ccc0cc00cc88cc88cc88cc88cc88cc00cc88cc00cc80cc80cc80cc80cc33cc33cc33cc33cc00ffffcc00ffffcc00cccccc00cccccc00cc00ffffffffcc00cc00cccccccccc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8c800000000c8c0c8c0c8c0c8c0c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbbbbb00000000bbbb3333bbbb3333bbbb0000bbbb0000bb33bb33bb33bb33aaaaffffaaaaffffaaaaffff00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaa00aa00
  | 5 => 0xeeee0000cccc0000eeeaccc0eeeaccc0eecceecceecceeccee00ee00ee00ee00ee00ee00cc00cc00ee00cc00ee00cc00ececececececececececececa0a0a0a0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0e0e0c0c0e0e0c0c0dddddddddddddddddddd5555dddd5555dddd0000dddd0000cfcfcccccfcfcccccfcccfcccfcccfccccffccffccccccccccccffffccccffffccccffff0000ffffccccccccffffffffcccccccccccccccccccccccccccc0000ccccccccccc0ccc0ccccccccc0c0c0c0cccccccc88888888cccccccc88880000cccccccc00000000ccccccc0ccccccc0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc0000cccc4444cccc4444
  | 6 => 0xf2f2f2f2f2f2f2f2f1f1f1f1f3f3f3f3f0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeeeeeeecccccccceeeeeeeecccc0000eeeeeeeeaaaaaaaaeeeeeeee88888888eeeeeeee00000000eeeecccceeeecccceeeecccceaeac0c0eeeecccccccccccceeeeccccaaaa0000eeeecccc88880000eeeecccc00000000eeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaa00000000eeee0000eeee0000
  | 7 => 0xfcfcf0f0f0f0f0f0fcfcf0f0cccc0000fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfcccfcccfcccf000f000fafafafafafafafafafafafafafaf0f0fafafafafafa0000fafafafafaf0faf0fafafafaf0f0f0f0fafafafa00000000fafaf0f0fafaf0f0fafac8c8fafac8c8fafa0000fafa0000faf0faf0faf0faf0faf0faf000000000faf0c8c0faf0c8c0fa00fa00fa00fa00fa00fa00f800f800f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f7f7f7f7f7f7f7f7f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f333333333f3f3f3f300000000f3f0f3f0f3f0f3f0f333f333f333f333
  | 8 => 0xffa00000ffa00000ff88ff88ff88ff88ff88ff88ff88ff00ff88ff88ff80ff80ff88ff88ff00ff00ff88ff00ff88ff00ff33ff33ff33ff33ff33ff33ff00ff00ff333333ff333333ff30ff30ff30ff30ff0fff0fff00ff00ff0cff0cff0cff0cff00ffffff00ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00cc00cc00ff00ff0000000000ff00cc00ff00cc00ff000000ff000000fefefafacccc0000fefeccccfefeccccfefe0000fcfc0000fefcfefcfefcfefcfefcfefc00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcfcfcfcfc0000fcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcfc00fcfcfc00fcfcf0f0fcfcf0f0
  | 9 => 0xfff0f0f0fff0f0f0fff00000fff00000ffeeffeeffccffccffeecccc00000000ffecffecffecffecffecccccffecccccffccffccffccffccffccffccffcc0000ffccffccff00ff00ffccffcc00000000ffccffc0ffccffc0ffccff00ffccff00ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaa0000ffaaffaaff88ff88ffaaffaaff00ff00ffaaffaa00000000ffaaff88ffaaff88ffaaff8800000000ffaaff00ffaaff00ffaaff00ff00ff00ffaacc88ffaa0000ffaa0000ffaa0000ffaa0000ff000000ffa8ffa8ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff80ffa0ff80
  | 10 => 0xffffcc00ffffcc00ffffc8c8ffffc8c8ffffc8c8ffff0000ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaa00000000ffff8888ffff8888ffff8888ffff0000ffff888800000000ffff5555ffff5555ffff3333ffff3333ffff0000ffff0000ffff0000cccc0000ffff0000aaaa0000ffff000088880000ffff000000000000fffcfffcfffcfffcfffcfffcfff0fff0fffcfffc00000000fffcf0f0fffcf0f0fffc0000fffc0000fffafff0fffafff0fff8fff8fff8fff8fff3fff3fff3fff3fff0fff0fff0fff0fff0fff0fff00000fff0fff0ff00ff00fff0fff0ccc0ccc0fff0fff000000000fff0ff00fff0ff00fff0ff00f0f00000
  | 11 => 0xffffffffffff0000fffffffffff0fff0ffffffffff00ff00fffffffff0f0f0f0ffffffffccccccccffffffffcccc0000ffffffffccc0ccc0ffffffffcc00cc00ffffffffc8c0c8c0ffffffffaaaaaaaaffffffffaaaa0000ffffffff88888888ffffffff88880000ffffffff55555555ffffffff00000000fffffff0fffffff0ffffffaaffff0000ffffffa0ffffffa0ffffff00ffffff00fffff0f0fffff0f0ffffeeeeffff0000ffffccccffffccccffffccccffff0000ffffcccc00000000ffffcc8800000000
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
  | 0 => 0x7f00001c1a006403206f00007ff8001c1fc07e03f07f00007ff8001c1fc06603306f00007f07f01c1e3ffe032fff00007f000ffc1e0065ffffff000000f8001c07c01e00f01f000000f8001c05c07e00d07f000000f8000005c01a00d010000000f8001c03c07e00307f000000f8001c03c00600300f00000000001c02000400200f000000f8001c01c00200100f00000007f01c003ffe000fff00000007f01c00319a00089f000000000ffc000001ffffff000000000ffc0000018cd89f
  | 1 => 0x3f80f80000e3c7863c3380003f80f8001ce3c60630330f003f8000001ce2078630238f003f80000ffce20605ffffff000000f8000021c1820c108000007ff8001c1fc07e03f07f00007ff800001fc07e03f00000007ff800001fc07e03c07000007ff8001c1fc07e03206f00007ff800001fc07e00000000007ff800001fc07803f07000007ff8001c1fc06403f06f00007ff800001fc00003f00000007ff800001fc00000000000007f0000001c007803c07000007ff8001c1bc06603306f
  | 2 => 0x1fc00007f01f24399a732fff1fc000000fff240801ffffff1fc000000fe3240801ccdc90003f80f8001ce3c7863c338f003f80f80000e3c7863c3000003f80f8001ce3c78630230f003f80f80000e3c786000000003f80f8001ce3c6043c330f003f80f80000e3c0003c3000003f8000001ce207843c238f003f80000000e007803c0380003f80f8001cc3c78630230f003f80f8001cc3c6043c330f003f8000001cc2060430230f003f80000000c20000302000003f80f8001ce3c7863c338f
  | 3 => 0x1fc000ffffe325f99bfffff01fc000ffffff25f99bfcff9f1fc000ffffff25f99bccdfff1fc000ffffe325f99bccdc901fc000fff00325f99a0000001fc000f80fe325c001fff0001fc000f80fe325c001ccd0001fc00007ffe3203981cc0c801fc000ffffe305f99bccdc901fc00007ffe3043819c0cc10000000fffffc01f19b8cd89f000000ffffe001f19b8cd890000000fff00001f19a000000000000f80fe001c0018cd0001fc00007ffff243fffccdfff1fc00007f01f243ffe400fff
  | 4 => 0x1fffff000fe3fe0e65fffff01fffff00001ffe0e64732fff1fffff000003fe0e647327601fffff000ffffe0665fff36f1fffff000ffffe0001ffffff1fffff000fe3fe0001fff000003fff00001cda066433236f003fff000ffcda0665ffffff003fff00001cda066433236f1fff80ffffe3e7ff9ffcff901fc07fffffe33ff9ffcffcf01fc000ffffff27f99fccfc9f1fc000ffffff25ffffccdfff1fc000ffffe325ffffccdff01fc000ffffff25f99bffffff1fc000fff01f25f99a33236f
  | 5 => 0xffc0000018cd89f0000000000000000000000000000000000000000000000001fffffffffe3fffffffffff0003fffffffe0dbf7ffbffbf01ffffff80003ffcfe67f37e01ffffff80003ffce7e73f7701ffffff8001fffce6673376f1ffffff80003ffce667337601fffff07fffffe3fffffffff1fffff07f01ffe3ffe732fff1fffff07f01ffe3ffe732fff1fffff07f003fe3ffe732ff01fffff00001ffe0e7e73277f1fffff000ffffe0e65ffffff1fffff000ffffe0e658cd89f
  | 6 => 0x7ffe00031998cc89000000007fffc0031818c088f00000007ffe00031818c088000000007ffe00031818c088000000007fffc00301980c81f000000ffffe001f19b8cd89000000007fffc00319b80c89f00000007ffe000301980c810000000000fe000000180c00000000007f01c003ffe000fff00000000001c00066400036f000000000ffc0000018cd89f00000000001c00000000000f000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0xffffe001f19b80c810000000fff01c01f19a00000f000000fff00001f19a000000000000fff00001f19a000000000000ffffe001f1818cd880000000f80ffc01c0018cd00f000000f80fe001c0018cd000000000f8000001c000000000000000ffffe001f19b8cd890000000f80ffc01c001ffffff000000f80fe001c001fff000000000f80fe001c0018cd000000000f8000001c000000000000000f8000001c00000000000000007fffc0031998cc89f000000000fe00000018cc000
  | 8 => 0x7f00000018006000000000007f00000018006003006000007ff8000039c1e20f10e000007f0000001800600300601fc000ffffff25f99bccdc9f1fc000ffffe325f99bccdc901fc000fff00325f99a0000001fc000ffffe325f99bccdc901fc000f80fe325c001ccd0001fc000ffffe325f99bccdc90000000fffffc01ffff8cdfff000000fff00001fffe000000000000fffffc01f19bffffff000000fffffc01f19b8cd89f000000ffffe001f19b8cd000000000ffffe001f19b8c0880
  | 9 => 0x3fff000ffcda0001ffffff003fff000000da0000332000003fff000000da0000000000003fff000000d80660330360003fff000000d80600330300003f8000001cc0060030030f003f80000000c00600300300003f80000000c00600300300003f80f80000c5c61a30d310003f8007f01cc03ffe300fff003f8000001cc0066430036f003f80000ffcc00601ffffff003f8000001cc0060033236f003f80000000c0060030030000007f00001c18006003006f00007f000000180060030060
  | 10 => 0x3ffff8001cdfc67e33236f003fff07f01cda3ffe332fff003fff07f01cda3ffe000fff003fff000ffcda0665ffffff003fff00001cda066433236f003fff000000da0664332000003fff000000da0664330360003fff000000da0664030060003fff00001cda066400000f003fff000000da0664000000003fff000000da0664000000003fff000000da0660332360003fff000000da0060332060003fff00001cda000033200f003fff000000da0000332000003fff000000da0664332360
  | 11 => 0x3ffff80000dbc000332000003ffff80fe0d9c661bfd360003fff07fffcda37e5bf2bef003f8007ffe0c03781bc0b80003f8007f000c03780300300003f80000fe0c00601bc0300003fff07fffcda367db3eb7f003fff07ffe0da367d80c81000007f07ffe018307983c87000007f07f00018307803006000007f000fe018006183c0601fffff00001ffe0e6473276f1fffff000003fe0e647327601fffff000003fe0000732000003ffff8001cfbc6643f336f003fff00001cfa07e43f23ef
  | 12 => 0x3fffffffe0dbf7ffbff000003ffffff01cdbf7fe33236f003ffffff000dbf7fe332000003ffffffffcdbf7ff8cd89f003ffffff01cdbf7fe00000f003ffffff000dbf7fe000000003ffff80ffcdbc665bff36f003ffff80fe0dbc6658fd060003ffff8001cdbc66433236f003ffff80fe0dbc6658cd000003ffff80000dbc664000000003ffff80000dbc664000000003ffffffffcdbf19bbff89f003ffffff000dbf19a332000003ffffff000dbf19a000000003ffff80fe0dbc001bff000
  | 13 => 0x1fc07fffffe31df9fbcfdcf01fc07f07ffe33c3879cfdcf01fc07f07ffff1e387dc3ec7f1fc07f07ffe31e387dc3cc701fc07fffffe31df87bc3dc701fc07f07ffff1c3fffc3cfff1fc07f07ffff1c3879ffffff1fc07f07ffe31c3879c3cc701fc07f07f0031c38780300601fc07f07f0031c38780000001fc07f000fe31c0001c3c0001fc07f07ffe3183861c30c601fc00007ffe3003819c0cc101fc000ffffff03f807c03c0f1fc00007ffe3003801c00c00003ffffffffcdbf7ffbffbff
  | 14 => 0x1fc07f07ffe31c39f9cfccf01fc07f07f0031c39f80000001fc07f000fe31c0061cfc0601fc00007ffe3003981cc0c801fc00007ffe3003981c00c001fc07f07ffff1c3879c3cc7f1fc07f07ffe31c3879c3cc701fc07f07ffe31c3879c3cc701fc07f07ffe31c3879c3cc701fffffffffe3fffffffffff01fc07fffffe33df9fbcfdcf01fc07fffffe33df9fbc3cc701fc07fffffe33df9fbccdc901fc07ffff0033df9fa0000001fc07f07ffe33c39f9cfccf01fc000ffffe325f99bccdc90
  | 15 => 0x1fffff07ffe3de3879c3cc701fffff07f003de38783320001fffff000fffde0665f3e36f1fffff000fe3de0001f3e0001fffff07ffe3dc3e79f3cf701fffff07ffffda3e65f32f6f1fffff07ffe3da3e65c00c001fc07fffffff1df9fbcfdcff1fc07fffffe31df9fbcfdc701fc07fffffe31df9fbcfd0001fc07fffffe31df9fbcfccf01fc07fffffe31df9fbc3cc701fc07ffff0031df9fa0000001fc07fffffe31df879cfdc701fc07ff80fff1dc061cfd06f1fc07ff80fe31dc001cfd000
  | 16 => 0x1fff8007f003e03f800000001fff80000fe3e00601fc03001fff80000fe3e00001fc00001ffffffff003dff9fa3320001ffffff80fffdfc665fff36f1ffffff80fe3dfc001f3e0001fffff07ffffde3ffdffefff1fffff07f003de3ffc0000001fffff07ffffde3e7df3ef7f1fffff07ffe3de3e7df3ec701fffff07ffe3de3e7df3e0001fffff07ffe3de3e7dc3cc701fffff07f01fde3e7c33236f1fffff07f003de3e7c0000001fffff07ffe3de3e01f3ef001fffff07ffe3de3879f3ec70
  | 17 => 0x1fff80000fe3e00001fcc0001fff8007ffffe03f81fc0f8f1fff8007ffe3e03f81fc0f801fff8007ffe3e03f81fc0f801fff8007ffe3e03f81fc0f801fff8007ffe3e03f81fc0f801fff80ffffe3e5ff9bfcdf901fff80ffffe3e5ff9bfc0f801fff80ffffe3e5f99bfcdc901fff8007ffe3e43f99fccf901fff80ffffe3e3ff87fc0f801fff8007ffffe23f85fc2f8f1fff8007ffffe03ffffc0fff1fff8007ffffe03f81ffffff1fff8007ffe3e03f81fc0f801fff8007f003e03f80300300
  | 18 => 0x1fff80ffffe3e1ff9bfcdf801fff80ffffe3e1ff9bfcd0001fff80ffffffe1ff9bfc0f8f1fff80ffffe3e1ff9bfc0f801fff80fff003e1ff9a0000001fff80ffffffe1ff81fcdf8f1fff80fff003e1ff800000001fff80ffffe3e1ff81fcdf801fff80ffffe3e1ff81fc0f801fff80f80fe3e1c601fcd0001fff80f80fe3e1c001fcd0001fff80f80fe3e1c001fc00001fff8007ffffe03f99fccf9f1fff8007ffe3e03f99fccf901fff8007ffe3e03f99fccf901fff8007ffe3e03f81fccf80
  | 19 => 0x1fffff07ffe3fc3879ffcc701fffff000fe3fc0001ffc0001ffffffffffffbffffff2fef1ffffff80003fbc6640000001fffff07fffffa3ffdffefff1fffff000ffffa0665ffe36f1fffff07fffffa3fe5ff2fef1fffff07ffe3fa3fe5ff20001fffff07ffe3fa3fe5fc0f801fffff07f003fa3fe40000001fffff07ffe3fa3fe1ff2fe01fffff07ffe3fa3f81ff2f801fffff000fe3fa0001ff20001fffff07ffe3f83fe1ff0fe01fffff000fe3f80061ff00601fff80ffffffe1ff9bfcdf9f
  | 20 => 0x1ffffff80003ffc0000000001fffff07fffffe3ffdffefff1fffff07ffe3fe3ffdffcff01fffff07f003fe3ffc0000001fffff07ffe3fe3879ffec701fffff000fe3fe0001ffe0001fffffffffe3fdfff9ffdff01fffff07fffffc3ff9ffcfff1fffffffffe3fdfffbffdff01fffff07ffe3fc3ff9ffcff01fffff07ffe3fc3ff9ffc0001fffff07ffe3fc3ff9fc0f801fffff07f003fc3ff83303601fffff07f003fc3ff80000001fffff07ffe3fc3f81ffcf801fffff07ffe3fc3f81c3c000
  | 21 => 0x1ffffff80fe3ffc601fff3001ffffff80fffffc061fff06f1ffffff80fe3ffc061fff0001ffffff80fe3ffc061fff0601ffffffffffffff19bfff89f1fffffffffe3fff19bfff0001ffffffff003fff19a0000001ffffff80fffffc001fff00f1ffffff80fe3ffc001fff0001ffffff80003ffc0000000001ffffff80fe3ffce65fff7601fffffffffe3fff99bfffc901ffffff80fe3ffc001fff0001ffffff80003ffc0003320001ffffff80fe3ffc0018cd0001ffffff80003ffc000000000
  | 22 => 0x1fffffffffffffffff8cd89f1fffffffffe3ffffff8cd0001ffffffff01ffffffe00000f1ffffffff003fffffe0000001ffffffff003fffffe7327601ffffffff003fffffe0000001fffffffffe3fffff9fffff01fffffffffe3ffff9bfff0001fffffffffe3ffff99ffff901fffffffffe3ffff81ffff801fffffffffe3fff879fffc701fffffffffe3fff7fffff0001ffffff80fffffc665fff36f1ffffff80fe3ffc665fff0001ffffff80003ffc6640000001ffffff80003ffc600000000
  | 23 => 0x1fffffffffe3fffffffff0001fffffffffe3ffffffffcff01fffffffffe3fffffffc0f801fffffffffe3ffffffc3cc701ffffffff01ffffffe33236f1ffffffff003fffffe3320001ffffffff003fffffe3303601ffffffff003fffffe3003001ffffffff003fffffe030060
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x64c99c993200a402e01703d0a54a94a952804801001f035060c18c1830002400600300c05cb97b972e4001eee000ffb03c78f78f1e4000000f77ff70e1c38c3870806c01600b00c0c58b18b162804803e008039081020020408048010008000064c99c9932002402e00303d060c18c1830002400600300c060c18c1830002400600300c060c18c1830002400600300c05cb97b972e4001eee000ffb04c9939932600012ae0009bb03c78f78f1e4000000f77ff702c58b58b1600000009579b7
  | 1 => 0x102040040810210100080000060c18c1830002400600300c04891291224000028600018a03c78f78f1e4000000f77ff71020400408102101000800000e5cb9cb97280ec03e01f03d0e1c38c387080ec03e01f00c0c58b18b16280ec03e01c0390e5cb9cb97280ec03e01f03d0c18308306080ec03e0080080a54a94a95280ec03801f0350e5cb9cb97280ec03e01f03d0a14284285080ec01001f0040810200204080ec0100080000850a10a14280c803801c031064c99c993200a402e01703d
  | 2 => 0x1c3873870e4000000620ff303c78f78f1e4000000f77ff700000000000000000000000016ad5ad5ab506343861c318e162c58c58b106343861c300c16ad5ad5ab506343861c318e142850850a1063438608000816ad5ad5ab506343861c318e1224484489106341001c300416ad5ad5ab506343861c318e10a1421428506103801c018216ad5ad5ab506343861c318e16ad5ad5ab506343861c318e068d1ad1a34042428614318e02040840810042400014300412a54a54a9502101001c3186
  | 3 => 0x193264264c9d25a1116a86401ab56a56ad5925a1111cb18619f3e73e7cfd25a111088ff3183060060c1925a111088000183060060c1925a1110880001a3468468d1925a111fff004183060060c1925a111088000102040040811212101080000183060060c1925a11108800008102002040904a0110080001cf9f39f3e7925b3bf0889bb183060060c1925a111088000183060060c1925a111088000183060060c1925a11108800005cb97b972e4001eee000ffb05cb97b972e4001eee000ffb
  | 4 => 0x10204204086900c4062064001c3873870e6900c40620ff3010204204086900c4062064003c78f78f1e6900c40f77ff703c78f78f1e6900000f77ff7020408408102900000f7700405cb97b972e6901eee620ffb03c78f78f1e6900c40f77ff703c78f78f1e6900c40f77ff7183060060c1925a111088000183060060c1925a1110880001e3c78c78f1927e11708b00c1dfbf7bf7efd25bfff088ffb193264264c9d25ad510886401bf7ef7efdfd25a111fffff71bf7ef7efdfd25a111fffff7
  | 5 => 0x2c58b58b1604a40009579b70204084081004a400095700400c1831830604812a89549b3193264264c9fb5ad516a8640193264264c9fb5ad516a8640112244244896b10d406a064009122422448e948c50628640070e1ce1c386924c4662364c010204204086900c4062064005cb97b972e6901eee620ffb05cb97b972e6901eee620ffb01c3873870e6900c40620ff3010204204086900c40620640054a95a952a6900c6e62067903c78f78f1e6900c40f77ff702c58b58b162900c409579b7
  | 6 => 0x18f1e31e3c796db3b99dc9b316eddbddbb716b73af9d79bf12a54a54a9516b73819d798610a1421428516133819c09820eddbbdbb7694ef2bf95f9bf1870e10e1c392db13989c8310cd9b39b36690cb2bf81c9bb0850a10a14290cb03981c8310850a10a14290cb03981c83105cb97b972e44a5eee000ffb07cf9ff9f3e44a5eee957fff06cd9bd9b3604a52ae9579bf06cd9bd9b3604a52ae9579bf060c18c183004a52ae95700c0408108102004a52ae00000802850a50a1404a5280957986
  | 7 => 0x1c78f18f1e396ff3bf89c8391efdfbdfbf796ff3bf9df9bf1e3c78c78f196ff3bf9df00c1c3870870e196ff3bf0880081ab56a56ad596ff3919df9861efdfbdfbf796ff3bf9df9bf1e3c78c78f196ff3bf9df00c1c3870870e196ff3bf0880081a3468468d196fe1119df0041bf7ef7efdfd6fe111fffff71a3468468d196fe111fff0041a3468468d196fe1119df0041a3468468d196fe1119df004183060060c196fe1110880001efdfbdfbf796ff3bf9df9bf1a3468468d196fe1119df004
  | 8 => 0x40810810202da5eee00000801c3873870e6d81ee8f74ff31162c52c58b6b91d68eb4e710142852850a6981c68e34e711efdfbdfbf796ff3bf9df9bf1c3870870e196ff3bf0880081c3870870e196ff3bf0880081a3468468d196fe1119df0041a3468468d196fe1119df00418b162162c5965b3919c89821ffffffffffd6fffff9dffff1c3870870e196fffff0880081ffffffffffd6ff3bfffffff1efdfbdfbf796ff3bf9df9bf1e3c78c78f196ff3bf9df00c1cb972972e596ff3bf9c898a
  | 9 => 0x3c78f78f1e6da4000f77ff7020408408102da4000f77004000000000002da400000000001c3873870e6d81ee8f74ff30183063060c6d81ec0f74fc207cf9ff9f3e6da5eeef77fff03870e70e1c6da5ec0f77fc601c3873870e6d81ee8f74ff30993263264ced49ed0f68fc205cb97b972e6d01eeef60ffb05cb97b972e6d01eeef60ffb03c78f78f1e6d01ec0f77ff703c78f78f1e6d01ec0f77ff70183063060c6d01ec0f60fc207cf9ff9f3e6da5eeef77fff054a95a952a6da5eeee34e79
  | 10 => 0xfdfbffbf7eededefef7ffff07cf9ff9f3e6da5eeef77fff05cb97b972e6da5eee000ffb07cf9ff9f3e6da5eeef77fff07cf9ff9f3e6da5eeef77fff060c18c18302da5eeef7700c05cb97b972e6da5eeef74ffb054a95a952a6da5eeee34e7906cd9bd9b362da5eee9579bf060c18c18302da5eee95700c040810810202da5eee00000803c78f78f1e6da5ee8f77ff703468d68d1a6da5c68f77e7506cd9bd9b362da52aef779bf060c18c18302da52aef7700c03060c60c186da4c40f77644
  | 11 => 0x1a3468468d1bffe111fff0041bf7ef7efdfffffff9fffff717efdffdfbf7fb7fefff7fff11a3463468d7f13fc1fe0fc211a3463468d7f13fc1fe0fc211a3463468d7f13fc1fe0fc20fdfbffbf7efdefefff7ffff0c58b18b162bdefeff81c8390952a52a54af9cbc79e3ce710952a52a54af9cbc79e3ce710952a52a54af9cbc79e3ce7107cf9ff9f3e6da5eeef77fff03060c60c186da4c40f77644020408408102da4000f7700417efdffdfbf6fb5feeff7fff17efdffdfbf6fb5feeff7fff
  | 12 => 0x1e3c78c78f1bfffffffff00c1fffffffffffffffffffffff1e3c78c78f1bfffffffff00c1efdfbdfbf7bffffff9df9bf1efdfbdfbf7bffffff9df9bf1c3870870e1bffffff0880081fffffffffffffffffffffff1f7efdefdfbffffffffffe7d1fffffffffffffffffffffff1e3c78c78f1bffffff9df00c1e3c78c78f1bffffff9df00c1c3870870e1bffffff0880081efdfbdfbf7bfff3bffff9bf1e3c78c78f1bfff3bffff00c1c3870870e1bfff3bf0880081a3468468d1bffe111fff004
  | 13 => 0x1972e52e5cbfbdbd79ebce710952a52a54af9cbc79e3ce710f5ebdebd7af9efc7fe3fe7d0d5ab5ab56af9efc7fe3ce790952a52a54af9cbc79e3ce710ddbb7bb76ef9cbeffe3cffb0bd7af7af5ef9cbc79f7fff70952a52a54af9cbc79e3ce710952a52a54af9cbc79e3ce7108102002040b9cbc7900800008102002040b9ca011e3c0000142852850a7983c69e34e710952a52a54af9cbc79e3ce71070e1ce1c387927c47e23e4c010204204087903c41e20e401fffffffffffffffffffffff
  | 14 => 0x19f3e73e7cfffdbff9ffcff3183060060c1bfdbff908800019f3e73e7cfffdbff9ffcff311a3463468d7f13fc1fe0fc211a3463468d7f13fc1fe0fc20fdfbffbf7efdefefff7ffff0f5ebdebd7afdefefff7fe7d0d5ab5ab56afdefeffe3ce790b56ad6ad5afdefc79f7fe751972e52e5cbfbdbd79ebce711972e52e5cbfbdbd79ebce711972e52e5cbfbdbd79ebce71183060060c1bbdbd79088000183060060c1bbdbd790880001972e52e5cbfbdbd79ebce71193264264c9fb5bd51ea8e40
  | 15 => 0x952a52a54afdefc79e3ce710a142842850bdefc79f7f0040fdfbffbf7efdefefff7ffff0a142842850bdee011f7f00409d3a73a74efdcbef9f7cff307cf9ff9f3e7da7eeff77fff050a14a14287da7eefe20e481fffffffffffffffffffffff1f7efdefdfbffffffffffe7d1e3c78c78f1bfffffffff00c1dfbf7bf7effffffffffcffb1d7af5af5ebfffffffebce791c3870870e1bffffff0880081b76ed6eddbffffd79fffe751fffffffffffffffffffffff1a3468468d1bffe111fff004
  | 16 => 0x102040040813f13fc108000011a3463468d7f13fc1fe0fc2102040040813f12101fe00001e3c78c78f1bfffffffff00c1fffffffffffffffffffffff1a3468468d1bffe111fff0041fffffffffffffffffffffff1c3870870e1bffffff0880080fdfbffbf7efdefefff7ffff0f5ebdebd7afdefefff7fe7d0e1c38c3870bdefefff7f00c0d5ab5ab56afdefeffe3ce790fdfbffbf7efdefefff7ffff0c183083060bdefeff0080080b972e72e5cfdefed1f7ffc60b56ad6ad5afdefc79f7fe75
  | 17 => 0x183060060c1bfda111ffc00017efdffdfbf7fb7fefff7fff17af5ef5ebd7fb7fefff7fce15ebd7bd7af7fb7fefff4ffb15ab56b56ad7fb7feffe0fca13a74e74e9d7fb7fc1ff7fc619b366366cdff5bfd1fe8fc219b366366cdff5bfd1fe8fc2183060060c1bf5a111fe800019b366366cdff5bfd1fe8fc215ab56b56ad7f37fc7fe0fca17af5ef5ebd7f37fc7fe3fce15ebd7bd7af7f13feffe0ffb13e7cf7cf9f7f13fc1ff7ff711a3463468d7f13fc1fe0fc211a3463468d7f13fc1fe0fc2
  | 18 => 0x1fbf7ef7efdfffffffffffce1e3c78c78f1bfffffffff00c1fffffffffffffffffffffff1dbb76b76edffffffffe8fca1c3870870e1bffffff0880081fffffffffffffffffffffff1c3870870e1bffffff0880081bb76e76eddfffffd1ffffc619b366366cdfffffd1fe8fc21e3c78c78f1bfffffffff00c1a3468468d1bffe111fff004183060060c1bffe111fe80001fffffffffffffffffffffff1dfbf7bf7effffffffffcffb19f3e73e7cfffdbff9ffcff319f3e73e7cfffdbff9ffcff3
  | 19 => 0x1972e52e5cbffdbd79ffce71183060060c1bfda111ffc0001fffffffffffffffffffffff1c3870870e1bffffff0880081fffffffffffffffffffffff1fffffffffffffffffffffff17efdffdfbf7fb7fefff7fff162c58c58b13fb7fefff700c15ab56b56ad7fb7feffe0fca142850850a13fb7fef08000813e7cf7cf9f7fb7fe9ff7ff713a74e74e9d7fb7fc1ff7fc6122448448913fb6101ff700411e3c73c78f7f93fe9ff4ff31162c52c58b7f93d69ff4e711fffffffffffffffffffffff
  | 20 => 0x183060060c1bffe1110880001fffffffffffffffffffffff1dfbf7bf7effffffffffcffb1c3870870e1bffffff0880081b76ed6eddbffffd79fffe751a3468468d1bffe111fff0041bf7ef7efdfffffff9fffff71fffffffffffffffffffffff19f3e73e7cfffdbff9ffcff319f3e73e7cfffdbff9ffcff3183060060c1bfdbff9ffc00019b366366cdffdbff9fe8fc219f3e73e7cfffdbff9ffcff3183060060c1bfdbff908800019b366366cdffdbfd1ffcfc2183060060c1bfdbfd1ebc000
  | 21 => 0x1bb76e76eddfffffd1ffffc61fffffffffffffffffffffff1e3c78c78f1bfffffffff00c1b76ed6eddbffffd79fffe751efdfbdfbf7bfff3bffff9bf1e3c78c78f1bfff3bffff00c1c3870870e1bfff3bf0880081efdfbdfbf7bfff3bffff9bf1e3c78c78f1bfff3bffff00c1c3870870e1bfff3bf0880081b366c66cd9fffed51fff6441a3468468d1bffe111fff0041a3468468d1bffe111fff0041a3468468d1bffe111fff0041a3468468d1bffe1119df0041a3468468d1bffe1119df004
  | 22 => 0x1efdfbdfbf7bffffff9df9bf1e3c78c78f1bffffff9df00c1efdfbdfbf7bffffff9df9bf1e3c78c78f1bffffff9df00c1d3a74a74e9fffffff6a86481c3870870e1bffffff0880081bf7ef7efdfffffff9fffff71e3c78c78f1bfffffffff00c1bf7ef7efdfffffff9fffff71bb76e76eddfffffd1ffffc61b76ed6eddbffffd79fffe751e3c78c78f1bfffffffff00c1fffffffffffffffffffffff1e3c78c78f1bfffffffff00c1c3870870e1bffffff0880081c3870870e1bffffff088008
  | 23 => 0x1e3c78c78f1bfffffffff00c1dfbf7bf7effffffffffcffb1dbb76b76edffffffffe8fca1d7af5af5ebfffffffebce791fffffffffffffffffffffff1e3c78c78f1bfffffffff00c1dfbf7bf7effffffffffcffb1dbb76b76edffffffffe8fca1dfbf7bf7effffffffffcffb
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 16)) 96 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 16)) 96 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 377 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 377 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 377 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 377 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 21
  | 6 => 415
  | 7 => 934
  | 8 => 303
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdd2f4925db82dea8cb8ab149a25074d499b987df7af8c9a46a6f7e6565be057b5f92d2705d488fcb5319573a4ffa14df3e4d38483d3cd7f138bbb76d384c88c737e8c8e4277f9f1418ae897e100bd77d05c4514e
  | 6, 0 => 0x102544410fa3ee440fa33f480f2cb92e0ef9fe140e0372dd0dff185d0df813330d8016560d4c2db70d3128a40d293e890d0bf4c00ca008b40c75999a0c52409d0c323b3b0bfd66db0be7f8b10be1fc280b19ec5d0aaf35580a31cc9b09c8a9ae09bf24210965bf4c092eaff50901959e08b0405a08aa2725084c7c790848355107ebe68907cfbf9d07cfa67407c32f3007780e07073fb6f2071f8a580708852306e46a0106bd048106a69863057c81770554bfc1053fbba704d347d5040a3d26036955b4034850a2033bc227033a797802f4c4ee02c55d2f02972e00022bbaf401b910d70187af8c017e0e4e0115a3ed00aed19b0089677d0044524c00267235
  | 6, 1 => 0x25c2270a246190f5241aa5492412c4e223f7ac5123e4cc3023b90d9c238709df2351586222764c432245d1042223827f21e8ea2a21d9a3c92197a12721673f5b20d4622d20c27bf02085a4881fced7761fb470031e7522721e4b244c1e4916e91e4704381e0dfa451d0314c71c29370a1bf17abc1b6729481b1d0ad21b0f52ed19ff1efe19e8936c19e849a1199df90a19829c07191b51ed190ac821189e3b0618309b5c17dcbd1117a944e317272edb1678e2d2163fd293161b628415beb15b15345e3814a853a71463197f136ac3b71346b82512b9f40f128e5d1c1282386212665d591181975a11722fa611585dbb112e62371120aa521102a3a3104e6953
  | 6, 2 => 0x443e763643993e6e42934d0f424d35b841cd5b5641a4a37d417619c440ef7bce4066ae7a4031a5be40070af63d95403c3d39a2263c23b8e23c1f96a13b52bc933b0e48e23a763dd63a6c32423a306c503a0427c039cb697539a491503911d06138682f8c37b0ea6637828235375771f03712cc8d36e2497b3686573136842bab3544812e33d95dd73361be0a32c03e313223b6b131bdfc8a318205e33174dd81314a3d81300185aa2fd9db5c2f1715e02f07fdd02eb295f22e65ad9e2e2c91c62ddb9da52dd374cb2d5a341e2cc8255c2c549abc2b96e0282b23fd5d2b13bebc2aaeb4f429a1514128e2024d28e01aa12778074e27635e0f26dfa9d12625f6ea
  | 6, 3 => 0x5ce19c8b5c082db85bebdcc35b7fbb755b7eb96f5ae4b5865a49f4fc5a21f539593c24745893feac588992ec57c7505157bb90a65793329356abc4ee569e743f560fc60c5609da215600e3e055c084a5558d01265548b1c954eca11b54c6fccb53a857f853973cef5233cbfe51907ac95113f6bf50b9d78b50b6c7dc500bdcdd4fe3dd1a4fc35a324fb0ce404f60503c4f5500874eb37b094e8756fc4d059c934c9770d74c5186b24c47ab744c32b4d04c0745b44bd126944b677cde4b46088a49bbb9034993518248cc967e4865afc447ec2e2547876ab44706e06e460f7c3845b329ce455a486f450e2d9144f21def44e88e9544a8f4da446dc7424461928c
  | 6, 4 => 0x80e5bb5a805879058058769b800dddb17ff920317ff1bdd57edcd40a7ceffc647cd8bc2d7a68d6f979b655fe76f2402a76779f13761f255c75f6e4417589cd947553180d74e326797485bd9a73c2edd773b5b9d0732d0fb3725d57fc7201e3d6712b464870f1a77970b5db20704330ff6db8472b6c3fca076c33f7906bce7b336bc904c86bc70c806bbfeaed6b8884e16b58caf76b3560756b14ffee69734e1868c0a0c06898077668849241674e27b066ed2e2966ae7ac966724eec6574b8aa64ecd11364a92f6b6496deea642747756419d3d863f42f8863dd0d4262d58ab5617157095fe3fa995f398ea85ee8ad615e7051115dc0657f5db5f0c25d73b149
  | 6, 5 => 0xbdc8ddfcbdab9f43bcf4a98cb786c03cb5f102d9b5dd3aeab3c95850b286528db200f501ae39f8eead19f641ab750baaab03bcd6aabd334aa7146f3aa50c4292a1b401e09f2c939c9ead96f29caa540c9b0c04389ab698cf9a14f250999d79c0990a2e5297fa6b05976500bc96f3b1e8955c196c94daf4549488b3ca93f2b5ab936f4cd692d7006e92c186c6928fecdd92848d3391dbb28d8f8c61978e8c04248dbd987e8d65da4b8d1cd9998d0cae778cd8f6798c7629a38a9f00ef89a62ec188caa0ad88249c3187f981cc8770ecdb86ff9e07867e80c486728b9a85d5ec2d8534c99c84d9454c849c914b83a0e12382e2ec8d825ef97c824e80cc81e7592a
  | 6, 6 => 0xf972dbc0f7842d7bf0cc4407eedb9f75ee9a6f5fee4d7d02ea654533e6ead958e6b621e5e5f1e159e5021e4fe34bd36ae2739e42de94cdc5dcab2fbad78acd49d583499fd3235ff7d18feb0dd10d06ccd029a113ccafa5ddc910a700c70f10bbc27a666ec2639e9fc262b850c072fa0dc0250b62c01fae87be6109ce
  | 7, 0 => 0x7b2cc5007a626640770ad6d075c432707527f3807524afd0704650f06ed0f5f067f25980679d819064e3e4d05f852dd05ca5d5205c6666d05a000ca0581889c055fe791055d8cab0543aaeb0524c0e504f94ed804ea17f104c6d65c04ab7deb048e30180485ed14046a8ff104675f810454b2ad0436753804213f5d040f705003e3455203dfb4760364070d0313b7220305d59c02f3715f02d3083102bdec4702a65d1b0285b9c8026adba3024a10970218678502090f5a01e544ff019c26f60173a61f015484160124f43f011465320101524800f53ebd00ecb58300eb38c400ca287900bab1ee00b1dea8008b97f3007005520054832f0037d7b80026902e
  | 7, 1 => 0xfe7e4ab0fdc0e220fc50ebc0fb1e14e0fab7bfc0f9a24ff0f6d64790f121b8e0f113e7c0ee4dd2e0eadf2b30e1dbf3b0de71db60dd8df3c0dcfcd110dad71980d97e7960d842d5e0d8328d80cdb71610cd55d750cc7618f0cb5d3d70ca041220c75999a0c6a4fb30c61e3de0c51d1110c46947c0c2dd4c70c2964cc0c214f900bfbc4fc0bf029610bcd548f0bbfe2450b9758d80b8c75ae0b8a27310b4b1dbd0b38b99d0aed9d0f0ac90d190a52551c0a5249d80a4e8df909f722a009dc0cb909d2e60909c6bf9e09bcc0d309ba047a0993acb3094328ba09171a8f08f20ef508eecc8808b419fb08a314e2087eb179087d038108544acc084d9c39082d3f76
  | 7, 2 => 0x17a944e317940faf178a56db1786d53a176ee0851768d8de175e984717569c181744ca99172b74fe1718f7c81711358c16fd260816e4192716d5264516bd097016b31825169d48921699aa0e1678e2d216733979166deb7a165f67af16534762164d190016475a671620825615bf969d15b9b12a15a70ad615822949156f9d0714f23c7c14ed62b914e9d5fa14e9603214cfbc4c14970010145b0d0114482761142aa4c613c4a9b013a8df3d139b9ee91388338a136a6034136653b6135e4e70134d30d11347d44f133947b012e1b94812e1aa8a11e6106f117fa31f1143192e111b78421103560c10fb3ecf10b27b6e1062fe17105098e31043eac51023e969
  | 7, 3 => 0x207a5aa1205ce6c02012b5621fe2bbff1fdd5f7d1facad661f7567841f67011d1f4fba501f2bef6f1f1bc77f1efb27ca1ee8d7871e824d541e5f40621e120feb1dfe4cb91da185791d9bfe771d2ea73d1d2d1e661d28345e1d1d526a1cee29fd1ce362481cb44a7f1c89a12f1c6ffd0b1c1d39501c1563711c0dae831bf17abc1be527841bdd26981bc6a1771bbc99961ba6c9aa1b5ca4b81b3d406c1b39d0b31b2ccd7e1afd1a4d1ace476b1aca26201abade061a68ec351986c39c194759b5192caa5e18f76f0c18edef7618d7705f18b17323188e228b1885b48f1870bd051856a22d182af7ea181b68111802f82717d4054f17d144a617bb805517aa9410
  | 7, 4 => 0x2bad07b22aff6cb52a85d5572a7735b02a5c329e2a525e9e2a4298bf2a3f9fbc29ced58929ca853c29b2a561295aeb0829505472294e5c2a290bb43b28f567e128ea412f28937e132849d509283b54a92821d546281c425d27ac8bb02764392c26f1733526edfd9526d677a026c6110c268fea4526537b9026412ce12614dfa226115b3c260be1eb25fa2fed253d37342539878f252bdef42502586a24c2865c24c10c1124a0cff5249362e22471bbcd241eb8a723c96d4c23bc4b5f23ba420023a6c0ba2379b3ad2362885e2352625122a01bbe2288a04222764c43227420bd22307f152223ce7221fe90ed21f6327021bba99121b3f62920b874e6208852a9
  | 7, 5 => 0x337e33eb334a26ee333d856e33341afb33328fd233111d3e32fc1dfc32e1cc3f32e0012032da67b732c18885328fbb1b326bf58a323c262c3206491931fafa3c31ceba033190824a31867c6c314a3d8130fe22a330f2eb0430c39d5f30b2b5ff30a84c7e306e64393055efe0304c2264304763af30256e5f2ffcf7442fee80042fa552cd2f8c96362f8933802f755fa62f6937542f52abae2f3cd86c2f3712742f2acd502f155a802ef1ce1d2ee41ac22eb328052eb295f22ea2ab292e78f7232e6f76c72e6dd0712e67f0fc2e60f8dc2e5d3a1a2e3d2aca2e139a422dde77542d3383032cec801b2c7cf4182bf7ae602bd6ecc62bd628e22bc6ae3f2bbab558
  | 7, 6 => 0x3d806fdb3d3b578e3cfb2e0d3cc780193c7a0c973c6423b43c470c4e3c364c753c2f16b93c02e2a73c01a6333c008cfe3becc6643bc8d4e23b72ff543b5e24e93b5d042f3b5abae73b2141f23b1d677f3b0144d73aa7755f3a7cd7683a774c0e3a63867e3a5137cf39f365e239c1cdbf39bb398739a0529f39906336397197303968e56f394c94343917cb2c3902ae4138ff837f38efbe6f38cec2a838899a6d383950f8382ec39537d98eaa375771f0374f0803373dd9bf35ee43ce35d76a7c359b0ce13581274c357cd4ac356a85fd351289ae350774db34e45ad634e3c7bb34b2d9c43455a4d63453e6aa340ded0133e55c7e33d93127338388c333815f45
  | 7, 7 => 0x4b86ba3d4b36f7574b156b694b1390e34acf75174ab59f7e4a60462349fe4ebc493330fa491610344896182c47fbf7a847f9939b47e8373247ddc22f479c442b478079b8476f44e54700d17146eb8a394647bad84640b6ed45ad5bc445819d30457f865d451dfac044e8185944cb1dfd43b0cc35435d3bd74352f81a433b1fbe431b617e42ac97d64283cefc4253f4c941ef0e1d41c2cde441b079b7414a4ff24144a4fe40fb1f4040d3063a409c605f4086cff34049ca9e4049a1094013b3e03fb9e6943fa2dea13f9d1c613f6ea8d43f335e113f2fdf513f166c8a3ef187863ecae4383eb66e073e6d0b043e6445313e44b38a3e41a7333ddfc8af3ddb6b90
  | 7, 8 => 0x5bbb0a025b3bd3a75b16024b5aec44e05ada5ff55aac01b25a49f4fc59e7932258afa27b588d8fed588c1cc65823eca25809199757d12aa757ad0382579c41fa5789a434576ff074576a17bb575e0d49574892fa573839ca57199caa57015e945693d9ea5686ab115684e7c556842fed5641c25b5638f571561aaf9d56144f3f560a67e855ff190b55d9f7c955a37972556de9aa5566e40b555f582754c2b78654a1f2dd53d69cb753b2e98f539b048b5326777852f5ecec52bc9b1b526243fe51e892de50e2cbe050d07d3150a2031d508da47a5048d67050173c87500bdcdd4f9c045f4f18f1784e744f2d4de924314d7b0dd14d5207f44c871f064bc80d91
  | 7, 9 => 0x6c883b6f6c41dbf06b5fdbef6accc91c6aae28c86aa015936a19779d69d44e6a69a5cc7069860ce7697727b9696a771668fecb4868d8fc77688ae2346889c15068675ded681a8e5b67f4469d67d2a3c767c4ebe267bf102667bac2aa67b6d95466bee37966a196ad669768fd668cb46466519cdf661e8e7a65a700546555e29a654b7f4f6548c3cd6496e289647cb86263f50cd563a6fd70633c4daa62f76fd962da7d7a62d194a362a795ff625b98c661e6d95361cae9516187ccf7612d40ec60c933f360923a5e60278f766010eede5f89d0ce5f0231ba5ebe95485e8e13c75e0a5af85deedaf15da57dd45d9482055ce19c8b5cd4ebe85cb5ea3b5c425b93
  | 7, 10 => 0x80d3be7880d112ab80406cc37fd101067ee100397e95b0737e360e437dac5b0c7d249b2a7d1c23407d08d1037cb002997c44e78d7b8386457b7233437b622c187a890dc07a7bf9367a7a57357a6d434d79e47b8779de1698796b3b9a7953279379530dd578ed5601786aa09178501a71783f29d277f876fd76a2919b768488ff766cf67b7669d998760fb8e0759bb40674f764c674dca9ae74cf538774a621ec749d434c748af66a7473aa9273e920b673c3003d73223f9272fd014872c50910729e1eb572786dfc7224a29671d5f46e7178542b7120efd87114164670e0a152709923a36e9325c86e41fa626da46c426d5a2cee6d445d666cd5b06c6cd4e2f4
  | 7, 11 => 0x954a72bb94011e6793edc9f393af4247939e958e92e446db91e1717a91c6034891137d8790faadb39080605390760d35905d5bfa9054f27b8fd876988fbffac58fb52f068f16e6818ec3fe5f8e39849c8e289d3c8d7b46888cf020068c053d2c8bfd276d8bbee1798b9e5b6e8aa166b389d26490898639fb8919430789180e7988d5809b889b015887f836b387583ec58702f6c286d982998675576a8671beff86610a5c85a0df3285545eb885283de68525482c84e4c7cd84e3122984bb35a08467be73846594f58458230c842b418d83c7d0cc83b44f8683a473e18373f0cb831653738306508982f032fa829023878245c9ec822314a2821b8ef780e5bb5a
  | 7, 12 => 0xb2dfe003b220d264b16ef5f1b1672e8aafd18467ae5393b1ae184462ae0a3d52aded69ecad8a58caaccec165ac8cb5efac62ef1fac0fe723aaa478cfaa75ddcea9cd2170a9ac75aea9734e81a8d7f2f4a83cb695a82f605ca7f0109fa7780f9aa6fee54da6f451c9a60bff69a5778e27a5384643a35885cfa30ec754a2d4094da2028124a12bba39a0e113649f34649e9f1a46ba9ec0372f9e7e76049e7d13dc9da9ab3b9d7d824b9d5d634d9d55cff99c4348a19bfda6719b85ac879b2492d49ad16a0e9ab663c19a71154a9a554217997a4ddc9976743b98fbc75a9877c961985a0b7a9833e69c9783fbb9976500bc96f3b1e8965e0b7995db82b795aece35
  | 7, 13 => 0xd1c12b37d0f21361cfbe5c6dcf5d4702cf240727ce6b6857ce6041a5cdd7e88dcdbcf1ddccfbd8b4ccce788eccb350c4ccaf0348cca3dc96cbe219cfcb312dc1cad0142bca4f714aca4897cec9d0ef1bc99b7fc2c8dfce31c8d9bab2c7d50412c73390dac6b6fcfdc6714bacc5fe531fc550f59bc441ee10c42c0ce9c4099e2cc4012743c232cd95c20cc9c6c1aa2ad9c0f52330c097531bbf20e213be9ba293be5a6225bdb30ca0bd9d708dbcfb2f6dbcb3067cbc199625bb5f6a62bb2fb1a0ba622a48ba5b5d69ba2786e1b983652ab9734c91b88506a6b788d941b723fb9bb53a2b36b50b7d25b4d3f486b4408b35b4356c1ab40affffb362618fb3559574
  | 7, 14 => 0xff2bb6d2ff04f6e3fd28273afcff7c7dfaa30ed3f8e20a91f63cdd97f4dec19af0e90db4f012d041eab566ebe95fed01e8cacfb0e80a9411e8054612e69303e5e3bb361ee374228de2c44cd5e14191aae1405d46df7039d4df0f9853de5f7c38dd1a2311dc601816dae20565da8a6471d9fd46e8d96affc3d7e297d7d69805c4d6667a49d56f45e0d564807ad4ddebc2d3a81b6bd298ace0
  | 8, 0 => 0x20fb165a20f769ed205ce6c01fddb5001f7c54151f6e28fd1ed15b0f1df983df1d80775c1d106e2e1c52cd381c45e4f21c1563711b6e64de1b6594e21b2ccd7e1af888ae1aacfa071a68ec351a5c3b921a514c41197b014b17d144a617659fc216fd260816f0756515ba7a4e151e5ab214e55cf314d8ac501483732514754cbb140c376f13c9120513614773135496d012b3ec14129821a110f7870510dbbc9210741c510f30efb70d29c7ab0c39b5e40bf685850bcd548f0ba6a2f50b7c06650b0bbc910aa20e66096e53cb092dc90f08a8b50206ed0f5f06aad318061d67d605584b7204f6948f0488211b0446973f0308ecda025e188c0255d9fe013d22a6
  | 8, 1 => 0x3a37524339ae74f6393bfba938e97bc2376bcb313765664236f28b443623166f35ee43ce3573c4ae3461c53c34000504338528d23367b1b532ed329532827da1322492f6321246143207fe8131e83bef306ab48c2ff0356c2fa0c1472f8fc6a62f45d43e2eaca4722e6c1fec2dcb93d02cd707e02c2cf7552c1a75722c112ce22ae17c982a5d00162a25ed25285418c62849d509281f0bcb2775b66b2762f466274aaff9272d1c1a27265cd7270d5c9126fe776326f1c6c026f139e926e3346126c769ee26598f0f26537b9026412ce12630a80b257f2ca9257b9647257a9b3c24971681241eb8a72412a02b23c2c79a23555b542352198e229031a5221e3233
  | 8, 2 => 0x6cd5b06c6b11a8746a4f1e5369dba4bc6892b94467fd2d786752212a6733c55865ce0baa6411a69b638d824d6292e13e6263d8cf61ffadf260fbeda5609616fe5e68630e5d3606c15d29561e5890e8905858b9b857861a0857019d8655ab0c0c559bfd34532d220652d1c2655138b8df513691f15125e538501b6f044f96f2824e9eea624d8051d54bb302af4b02963249847717479533c0470d89a5470a5e394622510243fca71443f90ea943ec5e0643282edc42af8d90428e0f934283cefc42450ee142094fdc41fa5cfa41ef0e1d401773313ff6786e3fcc86d13fa2dea13f8043b63ee5e1fe3e6d0b043da389cc3d4f98433c684fe33b0144d73a82c3dd
  | 8, 3 => 0xa6521f5aa0fb7237a076cfc79e530fa09dd7b31a9c519d549c35d2e19be6cbe29a74eeeb997a4ddc98b889dc9665d2e0941f556e936804ac9353a16c92f6958a92ebd02492e446db90ce89058f487ae18ec3fe5f8e16505a8e0401ab8bf2b8018be7914f8a6e6b168a148ea488333db387d6c0f486610a5c864ebbad8467be738385a2c98373f0cb836740288306295c82e2f580825d9448817fa08d813a259080dd7b1a7f59659a7f4716eb7d7d4f187b6e0d257996fa2e796b3b9a78bb5e5a78b7014a78196db777e2ad1377b88e9f77aed68b76d13b267667b054748af66a72ce915b72c17ae072a5b06d6ef6459b6ec064586d3deb9e6d22212b6cd95cd9
  | 8, 4 => 0xff37c961f7ead628f4feee75f4dec19af1290325f015476eefc5d1f3ef6c9e16ef6c0ef2ee7a3aaeee3a05a9edceb359e9181c4ce69303e5e4d1ffa3e3dacb3ae14191aae12e1064de5f7c38dca31729dbcc7f76dbb0b503d9bea86bd4244ff3d3fa8923d3f53b24d3e6b759cf14f5f4cd90e074cb602ee6ca4f714ac7cc0dc5c568529ec4067542c0580b34be88a1f2ba5b5d69ba4eacc6b8a345d6b89ef85ab89247b7b3edfa2cb305a7ccaff12cd0ad9a1feba7780f9aa68f8eac
  | 9, 0 => 0xe3dacb3ad03b3bbed01f714bca4f714ac8930c3baeb052cf9be6cbe294e58c0f936804ac87d6c0f477e2ad1377d5fc706d2a1aa257fc3e9557019d8653ed228a479bde4e36f28b44321246142a5d001627d66dfd26f139e924d970d423555b540de9bd93006541cd
  | 10, 0 => 0x87d6c0f4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def stateB : Nat → Nat → Nat
  | 5, 0 => 0x16aa9b49043c50054e22d8280f1401116c31d42825005aaa6d14e1c54016aa9c451c715005aaa68d4106969f116c2ad026f600445b0c555a094015388a35040150054d76b63e18d4014f88ba55682500445cec455a0940111622d4e86350054da4ab410056d53e68aad488260058622e755a09401116c309567a50055a22e755a094015388ba1567e500445b0c5559f94016a6c264e86e5
  | 6, 0 => 0x445b0ab410b806c009cb612482018058016a88b61044501b002d5116c221043260054e22ab411f040c00b555222821c8b1801536c2ad047c0bb002d55d88b612282600445b0ab4112c06c00a9b6156823e051800ec6c2ad040300b002d5116c2fd564d60054e22ab4a20858c00b7445b0c755a098015388b61043c05b000016aa9b612e8250054e22ab3e1e858c0094445b0c455a09801116c225043c01b002d5538cbbd56826005aa22d8559e886c00a9c69b0ab3e18d801116c2ace86e00b5da22f26c2ad047270053e22d855a0856d53a34b1b0ab3e18dc016c88aad0474163002d5116c18caa4960054e22d83e1ac78c0088b6184bf55a098015388b60a23c003002d5536c2ac9a176
  | 6, 1 => 0x5be22d85faacf8c00b544556820f00d8011173aad047c3a3002d511559d0dc2c6005aaa7226c2ad04c00bc53d5682160698016ab14460e8c413002d4d8559d0b81a6005aa69116c2acf4c00bc53e22d848a098016aa9c71b0ab41300222d855a94fc7460054e22d84e1f0c6c00a94de22d855a09801116c2fd56823e3002d55388bb556826005a9043c1606806c0088a08e83c160058016a88b618c821e30029f116c2ad043d60054db0ab3f1f034c00b5445b0993a18d8016a88aacfc73163002d5116c2ace2706005aa22e5410d806c00b5444e8631e0b18016a83a31041a01b002a1116c2acf863600445b0c05598c02c00b5445ceab3a135801536c2ad3e820d3002d55388c1d20826
  | 6, 2 => 0x4f24b116c2ad04c00b5445043c160098016aa9c6db09a413002d9116c32556826005aa22d8441d0c6c0088afd6cab411f1801116c22ce83c00b002d55388b9d564d6005aa2cd8410f006c0088b6156820e00d801116c2acf86301b002a71179b61567e6005aa22d8649d0c6c0088b6188823a0f18015388b618e7c31b002a7116f2ad047c6005ce22d8559d0c6c00bbd4e84d155a098016aa9c81b0ab3d3002d5116c208783a6005aaa6dc55a0834c0088b6188ab411798016a88ba156823a300222d8411d0a23c600445d0ab411f006c00b554e42d8559f98016aa9c41043c163002c3117836156826005aac5116c26904c00b554e68d84d2098016ab1445043c163002d5626c2f156826
  | 6, 3 => 0x5aa22d8559e826c00b9c4556823a0b1801536c2ed567e3e3002a7116c2acf05360054db0ab3f0682cc00b554e22d84d1f98016aa9c44fc3c163002a5116c2ad045160054e230748208f8c00a9c45b082288f18016a88b6198ab3cb002a7116c1e8f03c6005aaa5116c13478c0088b6156823e0c58016aa9c79b0ab3db002a74668a08780160054e22d855a08bec0088c29b0ab411f1801116c2fd567c26b54e3d116c2acfc7c7005aa22d8559d0b4c0088add5682018058015388b61567e30b00222d855a08f07460054e22f36c2acf4c00b536124820400d8014f88b6154821e35aa8d11792ad047270054e22821e0b002c00b554e22d85596d8016ab1445a6ab413002d5539a34d56826
  | 6, 4 => 0x53e5d116c2ad04c00b5445569e3d0b18016aa9b45043c033002d511559545802600445b0ab411f0ccc00b5445b0ab318c1801116c324f87431b002d51155a08e823600445b0ab4115402c00a9c449a3c160058016a88b612c821e3002a74ca3345568260054e22ab3194458c00b5445b0ab31955ad53e88b6156a4413802d5536c2087814600445b0ab41204e4c00b554e22d3559f98016a88b6192632ab002d55388aaca62c6005aaa74d68aad04c00b0c45b0ab4f135801116c2ad3c7a3c300222d855a510403600445b0823a8f002c00a9d3222ab410b18015288b61047c1e3002d553a338156826005aa22d8541d0c6c00b5208e83c160698015388b619aab413002df5388b60a23c6
  | 6, 5 => 0x5aaa711752a104c00ad445b0ab391358014f88b619eab413002a7116c2acf04d6005aa22d8559f8acc00b5445e4ab3a1ad8015388b61927c31b002a711671f0c62c6005aaa6eb6c2acfcc00b5445b0ab3d1558016aa9c75b0ab413002d5116c3215682600445b0ab3f1f0e8c0088b615674320058015388bd1b0ab3f3002d5116c28ce8636005aaa6d855a081cd6aa9cea42d855a09c01116c2ad3e823a3002a1116c2ad046160055e22d8559f0c6c00b9d4e8cd155a098016ab1c69b0ab413002d5116c2acfc556005aaa4ab410b034c00b554a22d848a098016aa9c455682123002d553410f0581a6005aa22e7411d078c00a9c45b0c25598d8015388b60a24d1e30029f116c2ad024d6
  | 6, 6 => 0x445b0ab3e17006c00a9c45b07c318b58015388b60f86323b00299116c2ad040360054e22d8410dc02c00b5445b0c93a1718016288b61567c26b002a6ab41144581a6005aa22d864aa904c00bc445b0ab3918d8016aa9a31041b0d3002a7216c208780160052a22d855a08f8c00b2c45b0c455a098016aa9934782c0d30029f11833615682600445b0ab3e18caac0088b617eab411458016aac445ceab413002e75388aac9a2c600582a7116c26904c00b0c45b0ab4109d8016aa9c45ce821e3002a711612ad042c6005aaa71977a0878c0088b615655268058016aa5445b0ab26b002d553a3349568260054e22d8559f07ec00b5445b0b3559d18015388b6196ab3e300222d855a8504726
  | 6, 7 => 0x445b0823a0f002c00b0c45b0ab3a18d8016a88b6156822a30029f117bb6156826005e222ab411c858c00b0c45e4d855a098016a88b60e8631e300222d83e18c78036bc53e8cd855a4904e00b554d568215069801116c2ad047c3cb002d5116c2ad042f60054e22d86728504c00b549a22d855a098015288b61568220b5e28d116c2ad047270053e23056c2ad04c00a7c45b0c655a098016aae361043c0d300222d8268f006016005e29f4668aad04c00b554e3cd8559bd8016e88b61567231b00222d85598ca20360054e22d8559f4c6c00a9c45b0ca55971ad553a334556a9413802d5116c2acf24d60054e230877aad04c00a9c45b08a410ed8016a88b61567331b002d5116c2ace85c6
  | 6, 8 => 0x5aa22d83d1d078c00b554db0821e035801116c2acf87331b00222d848a0806016005aaa7467020878c00b0c4556823a0b1801116c2acf8742e300222ab3a18c580160054db0ce5d9f0c6c00a9c45b0ab411318015388b4d043c00b002e15388bbd56826005aa22d855970aac0088b619c7c3180d8016c88b61567426b002a51155a95042c60053e22d84120478c00b5445b07e3a0f180173a9c85b0ab413002f14f88aac9a2c6005ba22ab411c858c0088aad04511600d8014f6c2ad041a0cb002a71155a08fa2c600445b0c655a08e4c00b54455682398b1add4688b615682393802d7116c134780360054e22d855a7c9ac00b554e72d84c209801536c2f1043c00b002b5116c2fd56826
  | 6, 9 => 0x54e22d8268f002c00b544504551e0b180178a7c85b0ab413002d51155a08742c6005aa22d8411e478c00b554a8cd155a098016a88b609a3c013002c5116c208f83c6005aaa711559c458c00a9c45b08b1a005801116c2ad3c823c3002d5116c2acdc55600585b0ab4106826c0088b61567e3e1cd8016ab1445b04d1e3002a7116c208782e600445b07c3a18c78c00b5445b0c9511d1801116c2ad045500300222d8411547801600445b0c4559d0c6c00aa445b0823e0e5801116c325887431b002b5116c208e43c6005aa22d83195478c0088b60e84d1e0058015388b6104781e3002a7116c2ace2016005aa22d8559d0a6c0055a08581a018058016aaa445b04d1cb00222d8612ad04036
  | 6, 10 => 0x54da2ab4101802c00a9c4588ab410b1801116c329043c01b002f14f88a08782c6005aa22d83a17078c00bc53db0bc55a0980178a7c460e8c413002d55288aac9a2c60054e22d855a0880c00b5445b08b2a8f18016a88b6156a22ab002d5116c2ace84f60054e22d84fa0878c00b55895682160698016aa9b61043c0830029f1155aa9042c60058e22d8612ad04c0088b615675318058015388b6156a527b00156823a0b03401600445b0c255a08e8c00a9c45d0ce55a09801535dad956823e300222d8411f07802600445b0c4559e8e8c00b52ace863160698016aa9c4562821135aaa5466c2ad248270044588ab411d058c00b559e3ed855a098016aa9d19a2ab38b0024b116c20878016
  | 6, 11 => 0x5aa22d8559d0e2c00b554e9cd14e2098016aa9445043c163002a5116c2ad0461600445b0821e0e802c00a7c45b0ab411398014668aad040300b002d4e755a08e81a6005aa22d85f2ad04c00a9c4618d855a098016aa9c85b0ab38b002a6ab268b0340160054e22d8612ac9ac00b554a42d855a098015388b9d568200b5e29f116c2ad046f7005aaa719410e058c00b554d567e16069801116c2acf855013002f14f88b4d56826005aaa7116c2acaec00005aaa6d255a094015388b614e7c1e3002d5116c2ace864600002a7116c2aca0a00b554e22d84e1c58015355a08581a00b002a7116c30956826005a956821606804c00b6445b0823a0f18016a88b9d567431b00222d85faad04016
  | 6, 12 => 0xb554da4ab4101980178a7c45b04d1e300222821e0b006016005e222d8411c878c00a7c45b0ab55135ad55388b61568137bdaaa7466c2ad247e700445b0ab41154a2c00b554e8cd1559f9801116c2ad5482393002d5116c2ac9a3a600445b0ab3e18c04d4f88b6156aa410f5c01216c2ad040300b00222d855a08fa736005aaa71e6c27104c00a9c45b082240f18014f88b6156823130029f1155a09022c6005caa74668aad04c00b0c45b0ab3a135a9f4688b61568240b802a72988b61567a6005aaa51169aad04c00b554dceab410698011155934580300b0029f116c2ad02636005e222d8559c89ac00b554e22d8298f18016aa9cedb098413002d553a1b4556826
  | 7, 0 => 0x2d55388b6104466005aaa6f46c2ad041a7005aaa7116c2acfc4f70054e22d8559f0e44d7005aaa7115baad3c827005aaa71183bbd5682700002d55388b85043c6005aaa71155a3104067005a9b0ab410682c03700002b35388b61043c6005aa23006c2ad04037005aaa7116c2acfc4d70054e73116c2ac9a017005e29f3088b6156827005d2d4d855a08e81a70054e22d855a08f8067005d2a72c88b6156827005aaa7116c13478397005d6a7116c208783b70054db0ab411f0c21a7005aac5116c295043c7005aa22d855a08dc037005aacb117e361568270054e22f46c2acf8637005aacb536c208781a700002a6d8559f0c61a60000222d855a11040360054e49116c2ad047c7005aaa6ab410f0581a7005aaa95388a08782c7005aa61116c208780370056aa7116c2ad04517
  | 7, 1 => 0x5aacd5388c1d1882700002d55b88b6156556005aaa7426c2ad041a7005aaa7116c28d04637005aacb116c2ad04557005aaa71155a08f62c7005aaa70e6c2ad042c7005aa8d116c2ad04037005aa22d8411d0e43c70054e73116c2acf8637005aaa7216c2ad4a827005aaa71184bbd56827005aa57116c2ad04037005d6d5116c208e83c7005aac7116c2ad042770056aa7116c208f83c70054e25116c2ac9a017005aaa711410f058277005aacd3e88b6156827005aaa7116c2ad04267005aa8d286c2ad047470054e22d8410f070017005aaa73f88aad042c7005aaa6d8410f03408700002d55388b9d568260054e22d855a0886017005aa22d8652ad040370044e22d855a08f8037005a9b0c95d2ad04747005e2d55390b61568270054e9d116c2ad047c700445b0ab411a006017
  | 7, 2 => 0x56aa7116c339568270054e22d852a087801700002d51155a0858036005a2a72b88b61568270054e23077a2ad047c7005aab1116c2ad045e7005aaa6d857aad041a7005aaa71177aad041e7005aa22d855a710474700445b0ab411d8e801700445b0ab410f006017005aaa7116c2ad04157005dea74288b615682700445b0ab4106806017005aaa71888b61043c7005e2a71179b61568270054e9f3788b6156827005aaa7116c208bc3c7005aaa7116c208823c700002a7216c2ad04016005aaa71e88aad042c70054e22d855a08fc7c70054e23076c2ad04007005aaa7116c2087822700002d55355934581a600002d5116c301043c6005aaa73955a49042c7005d2d553a334556827005d2a71155a08582970054e23076c208780170054e22d8411f0783970054e22d855a08c8017
  | 7, 3 => 0x2a6ab411f0581a6005aa22d855a949a037005aaa72d88b61567e7005aaa71155aa1042c70054e22d855a79047d700002d51178361043c6005aac5116c2ad046c7005a9b0d555a08340370054e69116c2ad04017005d2a7116c2acf8637005aaa73988aac9a2c7005aaa7116c2ad04077005aaa3116c2ad043c700002d55288b61043c6005aaa7116c2ad1c827005aa4f116c2ad047470054e22d8559f09a017005aaa71155aa9042c7005aaa6d864aad041a7005aaa71172361568270054e22d8410f058017005aaa7116c2ad2a827005aaa7126c2ad041a7005aaa7116fb61568270000222d85faad047c600002d55588b61043c60054e22d8410f076017005aa22ab411d05803700445b0ab4620806017ba5aaa7466c2ad24828005aaa74655a31041a7005aa22d855a08e85c7
  | 7, 4 => 0x5aa8cd855a4904037005aaa7469436156827005aaa71183a08782c7005aaa7116c2451e827005aac53788b61568270054e23036c2ad04017005aa230755a3104037005aa22d863aad04747005aa23046c2ad04747005aaa5116c34556827005aaa5117c36156827005aaa7196c2ad046c700002d55c6c2ad041a6005e2d55388c1d18827005aaa7117436156827005aa22d855a08e84970054e33116c2ad040170000222d85593406016004460ed855a08f8037005aacb116c2ad043970054e22d855a78f84d7005aaa7116c2ad04587005aaa711410f0702c700002d54668aad04036005aaa71155a08862c7005aa22d8411d078017005e2d53e88b6156827005aaa7116c2cd568270054e22d855a08f87a7005aaa7468cb61043c7005e2a7116c2ad043b7005aa22d855a0836037
  | 7, 5 => 0x222d8559f0c6036005a9b0ab4106826037005aa22d855a690403700002c3116c2ad3c826005aa22d855a08e83b7005aa22d845a0878037005aa22ab410f058037005aa22d8411d0783470055aa7116c2ad04637005aa22d855a08fc737005d2d55388aac9a2c70054e8d116c20878017005aa22d855a9504747005aa22ab410b03403700445b0ab52a08f8037005aaa71488b6156827005aaa71155a0858217005aaa7117f36156827005e2d55388b613482700002d5116c324e8636005aaa7116c208e43c7005e2d55388a08782c7005aa22d8411d0c63c7005aaa7116d361043c7005aa22d84f208e83c7005aa22d855a085203700002d553872ad042c6005aaa73988b6138827005e2d5536c2f1568270054e731155a08f82c7005aaa71183a95188270054e3d116c2acf8637
  | 7, 6 => 0x5aa22d855a081e037005aaa7116c209003c7005aa22d855a08e81d700592a7116c32956827005aaa73488aad042c700002a7116c3295663600002a6d85e2ad04016005aaa7326c2ad041a7005aaa7116c2ad38827005aa8d116c2ac9a037005aa22f46c2ad04037005aad353a334556827005aaa7116c2b9564d70000222d855a08e8016005aacd536c208781a7005aab93988b6156827005aaa7116c301043c7005aaa711410f0762c700002a71183a3104016005aa22fb6c2ad04037005aaa7116c29534827005aaa6d855a0834127005aaa71152a08782c7005e2a7116c32956827005aaa7116c2ac9a087005aa22d855a08e86170054e22ab410b04401700445b0ab411f0c20370054e8d116c2ad0400700002d5116c2ace863600002d5116c2ad040c6005aa6d116c2ad04747
  | 7, 7 => 0x2d55588b609a3c6005aa73116c2ad04037005aaa71178361043c7005aaa71988aad042c700002d511559345803600445b0ac55a08e8017005a9b0ab411a034037005aac71180361568270054e22d855a08f8087005aaa7116c2ad04057005aaa74f88b609a3c7005aaa71155a08581670054de8d855a08f81a7005aaa6d855aa1041a7005aa85116c2ad04037005d2a71155a08f82c7005aa22d85720878037005aaa72788b6156827005aa23006c2ad04747005aaa6d855a08d61a700002d55388b5d043c6005aaa72a88b615682700002a7116c2ad4a7e60054e22d85faad047c7005aa22d8602ad0401700002a71155a0858006005aaa7116c2ad3682700002d7116c2ac9a03600002a7116c26904016005aaa7116c2ad045c7005aaa7116c2acf467700002a711410f058016
  | 7, 8 => 0x445b0d055a080601700002a71169aad0401600445b0ab411d078017005aa230f6c20878037005cea7116c2ad042c7005aaa74188b61043c7005aaa7116c2ad04607005aaa7116c2cd564d70054e994688b6156827005aaa7116c3414a63700445b0ce5faad047c7005aa22d864aad04037005aaa7118236156827005aa22f06c2ad04017005aa73116c2ace86e7005aaa7076c208781a7005aaa74688a08782c7005aa22d8682acc6037005aa22d8559d0c63c7005aaa7116c2ad04497005aaa71169aad4a827005aaa7136c2ad2482700002a7116c208a23c6000029f116c2ad0481600002d5116c2acfc746005aaa7116c2acfc6c7005aaa74d88b61568270051a22d855a08f8037005aaa74668aad040370054e22d8572ad047c7005cea71183b6156827005e2d55388b4d56827
  | 7, 9 => 0x5aaa7116c2ad041e7005aac5116c2ad043c7005aa7f116c2ad04037005aaa7346c2ad041a7005aaa7116c2ad046a7005aaa72388b6156827005aa23076c2ad04557005aa22d855a08aa497005aaa7116c2ad04197005d6d55388b609a3c7005aaa7116c2ad042870054e230d55a085801700002d5116c2acf474600002d5536c2ad040d6005aaa7116c20878067005e2d5116c2ace84d7bc5aaa7116c2ad046f8005aaa71388b61564d7005aaa7116c2ace8637005aaa6d8410f0581a70054e22d8559f0c6037005aa9f116c2ad3c4d7005a9b0ab4620834037005aaa5116c2ad04637005aaa7116c324e86370054e22e56c208780170000222ab411f058036005aaa7116c2ad20827005aaa5116c2ad24827005aaa7116c208c63c7005aaa7116c279043c70054e9f116c208f83c7
  | 7, 10 => 0x5aaa73999b61248270054e27116c2ad047c700002b5116c2ad04726005cea74688b6156827005aaa7116c2ad04357005aa3d116c2ad04037005aaa7116c2ad384d7005aa22d8559d0c6557005aaa7116c2acf85c70053e22d855a79047c7005d222d855a950474700002d55f88b61043c6005aaa7196c2ad041a700002d5116c2acc6556005aaa7117cb61568270000222d8559d09a0160054e22e86c2ad047c70054e22d855a08de017005aaa7116c2ad1482700002a7116c225043c6005aaa739943615682700002a7116c2ad04786005aa22f26c2ad04557005aa22d855a9504557005aa22ef6c2ad04037005aaa7106c2ad18827005aac5116c2ad18827005aaa72c88b61043c7005aa27116c20878037005aaa7116c2acde637005e2d5116c2ad04557005aaa7116c2ad041d7
  | 7, 11 => 0x2d56288b61564d6005d2d55390b615682700002d55b88b60e83c600445b0ab411f0e8617005aaa7116c2c9564d700002a7116c2ad042e6005aaa71183b6150827005aaa71788b61043c7005aaa7116c339046370000222d8559f0e8636005aacf5390b6156827005aa22ab411d0782c7005aaa6d855a08341870054e22d8411f07833700445b0ab52a08f8747005aa22e56c2ad0474700445b0ab411d0aa017005bad5116c2ace84d7005aaa71171361043c70000222d855a08aa01600002d54a88b6156826005aaab5388b609a3c7005d6a7116c208f83c7005aaa7116c208fc3c7005aa93116c2ad04747005aaa7396c249042c7005aaa7115593458037005aa22d842a0878037005aaa7116c2d09a3c7005aaa7116c2acb84d7005aaa7036c2ad041a7005e222d855a08f8747
  | 7, 12 => 0x5aaa7116c1f0c63c7005aaa7116c24504467005aaa711812ad042c7005aaa7469f34556827005aa8d116c2ad04557005d2a71179b615682700002d55388aad04286005ba22d855a08f8747005aa22d856aad4a827005aaa71182361564d700002d51a6c2ad0474600002d553410f0581a60054e22ab411f058037005d6a7116c339568270054e22d855a087801700445e8d855a08f8037005aaa74f55a08581a7005aaa7116c2ad044270054e22ab4118c580170054e22ab4f20858017005aaa7336c2ad24827005aaa7116c1347801700002d55388b9504366005aaa74f88b6122827005aaa71155a08582b700002e75388aad042c600002d55383a31041a6005aaa7116c2acc6517005aa22d855a0878027005aa22d855a6504747005aaa71172a08782c7005aaa6ab410b0441a7
  | 7, 13 => 0x2d5116c2ad04796005aaa7116c2acfc1a70054e22d84113478017005aaa74888b6156827005e29f1183b615682700002d5116c2ac9a0260054e22d85caad04017005aaa711562ad042c7005aaa7116c2acc24d7005aa4b116c2ad4a8270054e22d855a08c65170054e22d8411f078017005aaa7117ab6156827005c6a7116c2ad042c7005aaa7116c2ac9a3b7005aaa7116c2ad040970054e22fc6c2ad04017005aaa7116c13478347005aaa7116c29d043c7005aaa73388b61564d7005aaa7116c2ad4a4d7005aaa71155a08582a700445b0ab4f208f872700002c5116c2ad047c6005aaa7116c18c9a3c7005aaa7116c2789a3c7005aaab116c2ad3c4d7005aaa7116c2ad04537005aaa7116c2ad044e7005aaa7116c2e156827005aa85116c2ad04747005aaa7116c2ad046d7
  | 7, 14 => 0x5aaa7116c2ad043e7005aa22d855a2104747005aaa71155a08782c7005aaa6e56c208781a7005aaa71172b61568270054e22d855a08aa0170000222d8410f0060160054e22d84f208f83c7005aaa9116c208e83c7005e29f116c2ad042c7005aa22d855a79047a7005aaa74988b6156827005aaa73588b6156827005d6d55355a08581a7005aaa711822ad18827005d2a7116c2ad04617005aa22d855a08aa027005aa22d864aad04747005aa22d855a2ce83c7000024b116c2ad04016005aaa7116c2ad187e7005aaa7116c2acf86e7005aea7116c2ad043c70054e22d8559d09a017005aa230b7836156827005aa22d8410f07603700002a7116c2ac9a016005aa22ab411d0aa2c7005aa22d852a08780370054e22d855a0cc601700002d51155a08aa2c6005aaa7117b36156827
  | 7, 15 => 0x5aaa6ab410b034017005e29f4688b6156827005aaa7116c30956827005aabd5388b6122827005aaa7116c245040170054e22d8559449a01700002a7116c2ad3e8260054e22d8559347801700002d5536c24904086005aa22d855a1d043c7005aaa711411f0782c7005aaa71177bb956827005aaa74668aad043c7005aaa7026c2ad041a7b554e8d116c2ad5282800445b0d155a080601700445f0d855a0806017005aaa6d8410f0340f70054e59116c208f83c7005aa23036c2ad04037005aac5116c34156827005aaa7116c2ad02637005d2d55388b6134827005d2d55388a08782c7005aaa71172b55568270058ea7116c2acf8637005aaa7116c2ad404d70054e7b116c2ad047c70054e22d8562ac9a0170000222d855a08f80260054e22d8559f0e8637005aaa71155a08a22c7
  | 7, 16 => 0x54e22d855a94f84d7005aaa71172b61564d7005aa23076c208e83c7005aaa7116c22cf83c7005aaa71155a09022c70054e22d955a3104017005cea7116c2ad044d7005aaa7116db6156827005aaa6d96c2ad041a7005aac7116c2ad04437005aa22d864aace84d7005aaa6ab410b034067005aea7116c2ac9a3c7005d2a7116c2ad4a4d7005e2a7116c208783b700002d9116c2ad04746005aaa71171b6156827005aaa6ab4118c581a7005aaa6ab4f208581a7005aa22d855aa104747b554e8d116c2ad048180000222d8652ad0403600002f14f88aad042c600002d5116c2ace85c6005d2d55388b4d56827005aaa7116fb61043c7005aa22d855aa9047470054e22d867208f86370054e59116c339568270054e22d855a0872017005aaa7216c2ad04037005aaa73188b6156827
  | 7, 17 => 0x5aaa71183a310403700445b0ab4118c0601700002d5116c2acfc7360054e22d8672acf8637005d2d5116c2ad0455700445b0c955a08f874700002d5116c1d0c63c6005aaa71155a08722c7005aaa71180b6156827005aa9f116c2ace863700596a7116c2ad0451700002d55488b6104396005d2d5116c2ace84d7005aa22da55a0858037005aaa6d85caad041a700002a7116c2ad4e7c6005aaa7426c2ad248270054db0ab4106822017005aa9f117936156827005e2d5116c208e83c7005aa22d8559d0c65e70054e22d8559f0c24d70059622d855a08f8727005aaa7116c2ad04627005aaa71155934782c7005b6d5116c2ace8637005aa9f116c279043c7005aa22d864aad04557005aaa7116c2087827700002a7116c2ad28826005aaa71588aad042c7005aaa7196c208d83c7
  | 7, 18 => 0x54e22d8672acfc7c7005aaa95388b609a3c7005aa8d116c208e83c7005aa22d855a8d04747005aa22d8559d0e4637005aaa7116c325564d7005d6d5116c2ace86370056aa7116c2acf8637b553e8d116c2ad04748005aa22f26c2ad047270054e9f1155a95042c7005aa89116c2ad0403700002d56288b61043c6005aa22d855a08d2037005aaa71155a084e227005aab9116c2ad043c7005dad5538f36156827005aaa71173aad04637005aaa7117daad1882700002d5116c2ace86e6005aaa7116c2ad0c827005d222d855a08f8747005aaa711410f058037005aaa7116c208b83c7005aaa6d85e2ad04037005aa22d855a08f8557005aaa7116c271043c7005aaa74288b61564d70000222d8411d0780160054e22d8411b078017005aaa71155a75042c7005aaa74655a4918827
  | 7, 19 => 0x5aab1116c2ace863700552a7116c208f83c7005aaa5116c2ad042c700002d5116c20878026bb5aa22f26c2ad047480054e22d864aad047c70054e22ce55a08f82c70054e22d855a08bc017005aaa711410f058257005aaa73388b61043c700002d511411d0782c6005aaa711411b0782c7005d2d52588b6156827005aaa71169aad04037005aac7116c27904637005aa22d8632ad4a827005aa22d855a08ec7470054e22d855a08f84a7005aaa71175361043c7005aac5116c34556827005aaa7346c34556827005aa22ab4f20858037005aa9f1155a08e82c7005aac5117c36156827005aaa7116c2ad04047005a9b4d855a0834037005aaa71182361043c700445b0ab411d0e4017b554e22d855aa9043d80054e22d8612ad047c7005aaa7116c2ad04647005aa22d8602ad4a827
  | 7, 20 => 0x445b0ab411d0c6017005aaa71155a08bc2c7005aaa7116c2ac9a437005aaa54688b61568270054e230755a0858017005aaa7116c2acdc687005aa22d8672ad04037005aaa7116c2ad504d700002d55388b60fc3c6005aaa74688b61043c7005aa22e56c208e83c7005aaa7116c2ace4637005aa22d855a78e8637005aa22ab411d0e42c7005aa9ed855a0834137005aaa7216c2ad043c7005aaa7116c1709a3c7005aaa7116c2ad544d70056aa71155a08f82c7005aaa73f88aad18827005cea7116c30d56827005e29f116c2ad044d7005aaa71183aad04227005aaa7116c229043c7005aaa73888b6156827005aaa7116c208dc3c7b551a22d855a08e8728005aac51155a95042c70054e22d8411d078017ad54e8d116c2ad047c800002a7116c20878016005aaa7116c208d43c7
  | 7, 21 => 0xb554e9f466c2ad24828005aaa6ab410b04e1a7005aaa72f88b6156827005aaa74688aad0422700002d553a3345043c6005aa22d864aad045e7b554e8d116c2ad0472800002d55388b6156536005aaa74fa334556827005aaab116c2ad4a4d70054e22d855a08f8437005aaa6d86aa08781a70054e22d85a2ad04017005aaa711823e156827005aac5116c2ad04637005e2d55388b609a3c7005aaa7116c345567e700002d55288aad042c6005dad51155a08e82c7005aaa7117c361567e70054e22d84620878017005aaa71183b609a3c700002d55388a08782c6005aa22d84110c78037005aaa7116c2ad006370054e22d855a08f82d70054e22f36c2ad043c7005aaa74b88b615682700445b0ab411f0e8037005aaa74688b6156717005aaa7116c3015663700002d5116c22ce83c6
  | 7, 22 => 0x5e2a7116c33956827005aaa74688b609a3c7005aaa71172b55043c70054e22d855a0868017005aaab116c2ad404d7005aaa7116c341565c7005aaa7117db61043c7005d2d5116c208e83c70054e22d855a08c60170054e22d8411f0c23c7005aa22d8559e8e8637005aaa7116c269043c7005aa22d844208e83c70054e22d8411f0783b7005aaa7396c35524827005aac71155a79042c7005aaa71172b61043c7005aaa6d855a08441a7005aa22d855a08c6027005aa22d855a08e85170054e0ed855a08340170054e8d1155a085801700002d5116c2acaa026005aa22d855a08e83c7005aaa71155a08e42c7005d2a7116c2acf84d7005aa22ab4f208e82c7005aaa7466c249043c70054e22d8559f0c65e7005aaa71178b6156827005aa22d864a08e83c700002a7116c13478016
  | 7, 23 => 0x5aaa6d846208781a7005aaa6dd6c2ad041a7005aaa71155a08682c70054e22d86820878017005aa22d86aa0878037005aaa71155a79042c7005e2d55355a08581a7005aaa74588b6156827005aac7116c2ad04557005e29f116c2ad046c7005aaa71688b61043c7005aaa7116c21d043c7005aaa70755a08581a70054e22d85a2ac9a01700445b0ce55a08f8037005aaa7116c2ad043d7005aaa7216c2ad30827005aaa71169aad043c700002d5116c2ad04556005d6a7116c2acf8637005aaa7116c2acfc63700002d55388934782c6005aaa7116c2ad046970054e59116c2ad04017005aaa74288b61043c7005aaa74f88aac9a2c70054e9d116c2ad04017005aa22ae55a0858037005aaa7116c2ad04717005aa22d8411f0e83c70054e22d855a080c017005aaa7116c2ad040a7
  | 7, 24 => 0x5aaa7116c219043c7b554e8d116c2acf8638005aaa7116c2a9043c700445b0ab411f0e8517005aaa74655a08581a70054e22d855a78f8637005dad55388aac9a2c700445b0ab411f0e83c7005aaa74ea334556827005aaa7396c249188270054e22d860aad3c827005aaa71155a08fc2c70054e22d8559f09a037005aaa7116c2ad04527005aaa5116c2ad044d7005aaa74668aad04067005aaa71177b61043c7004460ed855a08060170054e22d85598c9a017005aa22d855a08aa3c7005aaa7116c208f83c70054e22d8559f0c6017005aaa7117336156827005aaa71172b609a3c7005aaa74668aad3c827005aaa74e88aad042c7005aa22d8559d09a3c700002a6ab410b03401600002a7116c30956826005aa22d855a0902747005aaa7117fb6156827005aaa71155a0858067
  | 7, 25 => 0x5d6d55388bbd56827005bea7116c2acf83c7005d2a7116c208f83c700445b0ab41204f8747005caa7116c2ad388270000222ab410b006016005aaa7116c27104637005e29f116c2ad188270054e22ab4f208f82c7005aaa7116c1f09a3c700002d55388b6104376005e29f116c2ad043c700002f1116c2ad04726005aa22d8559d0c65c7005aaa74088b6156827005d2d55388b609a3c70000222d855a08f855600002d55390b61043c60051a22d855a0806017005c6a7116c2ad18827005aaa74788b6156827005aaa7116c2aca24d7005aaa74f90b6156827005aaa7116c2ac9a3c7005aaa71588b6156827005aaa71155a789a2c7005aaa711559f0c62c7005daa71155a08f82c70054e22d855a08a24a7005aa22d8559d0aa4d7005aaa7116c2a1043c700002d5116c2acaa4d6
  | 7, 26 => 0x5e2d51155a08e82c7005aaa6d855a0834087005aa8d116c2ace8637005aaa7116c2ad3a4d7005d2d55355a08581a7005aa22d85faad047c7bc5aa8d116c2ad047480054e22d855a08b8017005b2a7116c2ad046370054e22d855a7104017005aaa7116c2ad045d7005aaa7116c2acb8347005aaa711703615682700002c3116c2ad04746005aaa5116c2ad046c700002d5536c2f1043c6005aaa7116c2ad024d700002d5116c208e83c6005aaa74f88a08782c700445b0ab52a08e8017005aaa74f6c2f156827005aab7116c32556747005aaa7468f36156827005aaa74f88c1d188270054e22d868a087801700002f14f88b61564d6005e2d5116c2ace8637005aaa71155a0858267005aaa7116c208ee3c7005aaa74388b6156827005aaa71155a0858087005aaa74e88b6138827
  | 7, 27 => 0x5aa22d8411d0aa3c700002d5116c2ad043a6005aaa74668aad3882700445b0ab4113406017005aaa711833615682700002d5116c1d09a3c6005aaa7116c208de3c7005aaa7468cb615682700002d55388b6156716005aaa7116c2ad04467005aaa711582ad042c7005aa22d855a789a037005aa9f116c2ace84d7b554e9f116c2ad046f80054e22d855a4d04017005aaa71155a08b82c70054e22d8559d0c601700002d55388b61043c6005aaa71155a71042c70054e22d8410f068017005aaa7116c2ad045970054e22fa6c2ad040170054e22d84118c78017005e29f116c34156827005aa22d855a08ca037005caa74688b6156827005aaa7116c33d5682700002d55388b4d043c60054e22d855a08a2037005aaa74f88b4d56827005aa22d855a9904747005aaa6ab411f0581a7
  | 7, 28 => 0x5aaa7116c2ad0444700002d55355a08581a600002d55368aad04066005aaa7116c275043c7005aaa74788b61043c7005e29f116c34556827005aaa7116c209023c7005aaa7116c2ace44d7005e2d55388aac9a2c7005aaa7116c2ad0406700002a7116c3115682600002f14f88b61043c6005aaa7396c35124827005aaa7076c2ad041a700002d55388aacfc2c600002d55288b61564d600445b0ab411f0e872700002d55388b609a3c6bc5aaa7466c2ad24828005aaa74688b61567e7005aaa7116c2ad041f7000029f116c2ad548260054e22ab411d058017005e2d553a33455682700002d55388b6116346005aaa7116c208a23c7005aaa711410f0682c7005aaa7114118c782c70000222d8411f0e83c6005aa22d855a08e83470053e22d855a08f8747005aac5116c2ad4a4d7
  | 7, 29 => 0x5aaa71170361043c70053e22d855a953c827005aaa74e88b61564d7005e29f116c2ad04637005aaa7116c2ac9a067005aaa7116c2ac9a347
  | 8, 0 => 0x5aa9f116c2ad3c827005aaa7116c2ad04277005aa23076c2ad04747b554e23076c2ad046c8005aaa7116c345043c7005aaa7117c361043c7b554e9f116c34556828b554e9f117c36156828b55a6a74688b6156828005aaa7116c359043c7b554e22d855a0858038005aaa7116c2ad047f7b5596a7116c2ad043c800002d51155a0858036b554e22d855a2d043c8b5596a7116c2ad041a8005aaa74f88b61043c7b554e22d8682ad3c828005aaa7396c2ad041a7005aacd116c2ad04747b554e23076c2ad04038005aa8d116c2ad04037005aaa7116c2b956827005aaa71155a08f82c7b554e22d8682ad04018005aaa6d855a08340f70054e59116c2ad047c7005aaa7116c2ad04087005d2d55388aad042c7b554e230f6c3555682800002d55188b6156826b554e8d116c2ad047c8
  | 8, 1 => 0x5aaa71179b6156827005aaa7116c20878017005aa73116c2ad0403700002d5538836156826005aaa7117eb615682700002d56288b61568260054e22d86aaad04017b559aa7116c2ad04688005bad5116c2ad04747005aaa7116c2f556827b554e6f116c2ad4a828005aaa71155a0858037005aaa7116c2ad045c700596a7116c2ad047c7b554e22d86aaad4a828005aaa7116c2ad38827b554e230f6c2ad18828b554e73116c2ad047c80000222d855a08e80160054e22d855a08d8017b5552a7116c2ad043c8b554e230f6c2ad043c800002d5116c2ace8636b554e8d116c2ad04038005aa22d855a9504747b554e22d855a95046c8005d6d55388b61043c7b554e22f46c2ad047c8005e2d5116c2ad04747bc5aaa7116c2ad046c8005aaa71388b6156827005aacb5388b61564d7
  | 8, 2 => 0x54e22d855a08e801700002a7116c2ad04016b558ea7116c2ad042c800002d5116c2ad04026005aaa7116c2ace8637005aaa7116c2ad04617b554e22d855a9504748005aaa7116c2ad043b7005aaa7116c20878347005aaa71155a0858257005aaa7117936156827005aaa73388b615682700002d51155a08e82c6005aaa71155a08d82c7005aaa7116c2ad4a827b554e22d868aad04018b554e22f86c2ad04018005aaa7117d36156827005aaa7116c208c63c7005aaa7116c279043c7b559aa7116c2ad18828005aaa7116c249043c7005aaa7117536156827b554e23078136156828b554e9f116c2ad04638005aaa7118236156827ba5aaa7116c2ad044d8b554e9f116c2ad24828005aaa71183b6156827b554e22d855a08c65e8b6daaa7116c2ad04638005aa8d116c2ad04747
  | 8, 3 => 0x5aaa6d86aaad041a7b554e22d855a49040180054e22d96c2ad04017005e2d55388b61564d70054e22d855a3104017005aaa71183b61564d700002d55388aad042c6b554e8d116c2ad046f80054e22d855a08780170054e22d855a0834017b558ea74688b6156828b554e22d855a951882800002d75388b6156826b554e22d855a08782c8b554e22d855a08581a8b554e22d855a95043c800002d55388b61567e6005aaa74688b6156827b554e22d855a95041a8bc5aaa7116c2ad18828bc5aaa7116c2ad043c8bc5aaa7116c2ad041a80054e22d8562ad04017005aaa7116c32956827badaaa7116c2ad04638b554e8d3e88b6156828b554e23076c2ad041a8005aaa6d855a0834167005aa22d855a089a037b554e22d868aad3c828005aaa7116c2ad046e7b554e22f86c2ad3c828
  | 8, 4 => 0x5aaa7116c34156637b554e22e56c2ad043c8bc5aaa7116c3415682800002d55388aac9a2c6005aaa74288b615682700002d75388b61564d6005aa22d855a08f8747005aaa7116c2ad040f7005aaa74688b61564d7005aaa7117db6156827005d2d5116c2ad04747ba5aaa7116c2ad046c80054e22d855a08f8617005aaa7116c2ad34827005aaa7116c22d043c7005aaa71155a08782c7005aaa7116c2ad44827005aaa71155a08581a70054e22d855a95047c7005aaa71172b6156827005aaa7466c2ad24827b554e73116c35556828b554e22d855a7904638005aa22d864aad04747005aaa71183aad18827005d2a7116c2ad4a82700002a7116c2ac9a016b554e8d116c2ad043c8b554e22d855a089a03800002d553a334556826005aaa7116c2ad4a4d7b554e22d855a08c6018
  | 8, 5 => 0x2a7116c20878016005aaa7116c2acf84d7005aaa7116c208782c7005aaa7116c208783b7b554e9f116c2ad042c8005d2d55388b61564d7005e2d55388b61043c700002d55390b6156826005aaa71183b61043c7b554e9f1183b6156828b554e22d855a089a3c8b554e22d855a08f83c8005aaa7116c20878387005aaa7116c2ad04437ba5aaa7116c2ad18828005aaa7116c2ad50827005aaa7116c2ad54827005aa22d855a08e8037b554e22d855a08d8038b554e73116c2ad18828005aaa71177b6156827b554e22d855a08f8748005aaa7116c2ad047c7005aaa73f88b615682700002d55c88b6156826b7daaa7116c2ad043c8005aaa6d855a31041a7005aaa95388b61043c70054e22d8682ad04017005aa22d86aaad04037b554e22d864aad04748005aaa7116c32556827
  | 8, 6 => 0x2d55388b4d56826005aa22d855a08e83c7b554e22d855a08d83c8b554e22d855a49042c8b554e22d855a953c828005d6d55388aad042c7b554e22ea6c2ad04638005aaa7116c2ac9a037bc5aaa7116c2ad04638b554e23076c2ad04638b554e23076c2ad3c828badaaa74688b615682800002a7116c3295682600002d55388b613482600002d55388a08782c6b554e22d855a087803800002d5536c2f156826b554e22d855a08c65c800002d5116c2ad04746b554e230d6c2ad042c8005aaa74f88aad042c7bb5aaa71183b615682800002d55388c1d18826005aaa74688b61043c7b554e9f4688b61568280054e22d868aad040170054e22f86c2ad04017005d2a7116c2ad047c7badaaa71183b6156828bc5aaa7116c34556828bc5aaa7117c3615682800002a71179b6156826
  | 8, 7 => 0x5aaa7116c2ad0481700002f14f88b6156826b554e22d855a31043c80054e22d855a0d04017b554e73116c35156828ba5aaa7116c34556828ba5aaa7117c3615682800002d55388b61564d6005aaa7116c2089a3c7005aaa7116c208f83c7b554e9f116c2ad044d8005d2d55388b61043c7005aaa7116c2ad04517005aaa7116c2ad043c7b554e9d4688b6156828005aaa71155a08c62c70000222d855a08f8746005aaa71155a79042c7b554e8d116c2ad04068005aa22d855a08e855700002d5116c2ad04556b554e8d116c2ad04638b554e8d116c2ad3c82800002d5116c2ace84d6005aaa7116c2ad046f7005dad55388aad042c7005bed55388b61043c70054e22d855a08f803700002d55388b61568260054e22d855a08c60170054e22d855a7904017005aaa71172b61043c7
  | 8, 8 => 0x5aaa7116c2ad04637005aaa7076c2ad041a7005aaa74688aad042c700002d55388b609a3c6005aaa74f88b61564d7b554e22d868aad043c8b554e22f86c2ad043c8005aaa7116c2d156827b554e9f116c2ad043c8005aaa7116c2ad04727005e2d55388aad042c7005aa22d855a08e8637bc5aaa74688b6156828b554e8d1183b615682800002d55288b615682600002d55388b61043c6b554e22d8662ad4a828b554e8d116c2ad38828005aa22d855a08e8727bc5aaa71183b6156828005aac5116c2ad4a82700002d5116c208e83c6005aaa7116c208d83c7005aa22d855a7904037005aa9f116c2ad04747b554e9f116c2ad046c8b554e22d855a79044d8b554e22d855a08f8638ba5aaa7116c2ad04638005aaa7116c2ad3a827005aaa7116c2ac9a3c700002df5388b61567c6
  | 8, 9 => 0x222d855a0806016005aaa7116c2acc64d7bc5aaa7116c2ad044d800002d55355a08581a6005aaa7116c341043c7b554e22d855a4918828b554e73116c2ad046e8b554e9f116c34156828b554e22d855a08c63c8005aaab5388b61564d7005aaa7116c2ad047e7005aaa7116c2d1564d7005aaa74e88b6156827005aaa7116c2ad04067005aaa7116c2ad04347
  | 9, 0 => 0x2d55388b61568231bdaaa7116c34556827b554e22f86c2ad04e00b554e22d8410f1ad553a7c45b0ab413daaa7116c34156827005aaa7116c2ac9ad6aa9c45b0ab46209ed55388b6156821e3802d55388b6156826005aa22d855a08e8d6aa9c45b0ab411b1ed55388b61568201bdaaa7116c2ad044d7b554e22d855a08f8f74b554e22d855a09edf6aa9c45b0ab413802d55388aad042c6b554e8d116c2ad04e00a9c45b0ab41005ad55388b615682163daaa7116c2ad4a827bc5aaa7116c2ad04f6aa9c460ed855a09ed55388c3db0ab413daacb5388b6156827
  | 10, 0 => 0x2d55388b6156826
  | _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 32)) (stateW s) (j % 32); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 52
  | 6 => 873
  | 7 => 2336
  | 8 => 445
  | _ => 0
def cvW : Nat → Nat
  | 4 => 32
  | 5 => 44
  | 6 => 32
  | 7 => 24
  | 8 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x74c58834
  | 5, 0 => 0xf8a386d1f84343b4eaf67624da925855d705afacce96eb4dc4b60bceb7e39b41af624c61aec6a3bdadb48c37a811d0f491f3406e8b5281208ac284ee7f4be6cf779b50ad773324c870c6485b6d1b00166a96e43b69df975a698f987760f47e0e5db89cb6541952e94baafd614b3ef7634825f8a24783c7bb4447d6df427e92e940d306c53f7f01463ac1e2542e73a8612d1965062a4bd69c257da0c32436bbcf1f1360371e2302921c6223f81c61a7f61aa35b551a57a631181a4814159a417e136a85500d65fa100d187773034b6edb
  | 6, 0 => 0x7748d7d0758404b072dae2d0709a49306ff5c4106f9638106d080b806b80c4a06b39cea06a8427e06a5962d06623406062f016d062c6e7506005951058a933d058144cf0568e64f0543a8c6054038fd053502a9052bda820512253904f918a204e050e504dca47804cfadd904cb06ca04c490f904b7c78404ad656b049934360495ed6c048fc90f048e30180483470b047d69c30470c4e2046d187503a9abc80317f41503116c5502d32bbd02d3083102bac0aa0285b9c80255d9fe022c58fe0229f259021922ea019adf4f017135f40149ef580149722d012d0dbf0111434c00fcde8c00ee2a1c00dd21bb00c9be1900c46e2100bab1ee007b755a005f7fd0
  | 6, 1 => 0xe24d9eb0e1f319e0e1211d40ddf7a860dd8df3c0da98bf30da15aa10d80abb40d708c420d56b4ab0d53083e0d390a850d2145fe0d203bcc0ccd64f00cb84a2b0c99ac970c8a3c810c8763fc0c6a4fb30c5df9cf0c29256f0c259b0c0bf230c50be692cf0bcd548f0b92beed0b7c120a0b7b6d830b6e3c880b492c8b0b3bf8ce0ad8a2ee0acc6bf50a8fb4cb0a7468540a612bb80a5654d60a36faf40a367a8909e0c5aa09cd9c0f09ba047a09a01a0609917de009306e2108f9db9508eecc8808ebe21708d1287f08ce1cf508b419fb08886ef9086a4e17085ff21d0852b04a084738260840126e0811f91a07b11d2a079da225079881700790904507868f7d
  | 6, 2 => 0x1723826e16e5082616e3131f16ae16b91695c4b61665e4ec16271d351623154e162082561617ce0a160ba6ab15c688e9159a417e159176241545cb881507076714d4ce9214c1e9961482e16414252bc713ac8fdd13978f52138d4e4f1388338a136a85501347d44f133c23911305752e12f75d3b12c0dc5f12b6165112a2dada12735c39125f416e12035b7d11ca4fbb11bf6e3c11bf44b211bb1249119dee3a1172222f114876451143192e1118d23910943ec8108431291083b07c104cb2b01035a2331022462f0fe7e4ab0f9a24ff0f94da270f4961b70ef065580eda5a340ed0fae30ec34e670ec150a60e88197d0e81f21b0e425b2b0e350cc60e28886f
  | 6, 3 => 0x1f07f4981eec68631e6ce4fb1e60f2bc1e4357cb1dfd25341dde25021ddc2b421dca0f681d5efd0f1d33156a1d1d526a1d07c7bd1d0238581cc424e91cbfb99e1cb44a7f1ca86bd61c7b77dd1c72300c1c6ffd0b1c3c1a3e1c1d39501bf457b61beb64f71bdeece51b8c96d51b82e7d71b755bfc1b5ca4b81b56dbd41b3d406c1b1dcce91b142a691b067d541b0589551ab1b0ed1a96f1511a68ec351a14520019f22e3e19d7981219d61f8719cd997d19bb6ada19b3b2b519a10fe2195a48491934591c18edef7618c1c76f185f3939185ba294183d71d318261ef6181c0566181882411800433e17f3504017d7098817d144a617a2ffa11786d53a177185ca
  | 6, 4 => 0x27d2cb9a27983e78277372c42767f02b276582752743d2a927054e5626fe776326d677a026caf26b269be1fe2633e674262dddd3262c939b262ab3032612d1e1260be1eb25b8c58025a0534f257977362572d6f22553241c2541fa782519a37824fd3dff245fd2c92402fa9b23f9ac0d23f7ef9923bd3d0c23aa2fed239114f12344765c231d095d22804d2f227420bd22741039226448192238935d22307f15222a0f1e22087f52219162a42157d5e6211c5ef721052c9420f8e6ab20c700e220b58256207a5aa12064da0c2042bc6220329a2e2022d97d1fff21c51fddb5001fdd5f7d1fa2c9db1f886efc1f6e28fd1f3cad371f3b0f6e1f36094b1f2889e3
  | 6, 5 => 0x333d856e32e007e132db490932c4a366326ccb3e326bf579322492f631c8bd37314d2add313d29543129a56730fe22a330c4556d30a2537e308b82cb302d443e2fa3b3bd2f96ddbc2f8933802f4d4b5a2f3461522f1947222ee5b5d42ee47cbf2ee41ac22e91569b2e7b130d2e78f7232e60f8dc2e3d2aca2e1b4e1b2df45a652d9341a72d85267d2d5437e32cfdfa642cfa259f2c9be86a2c578b102c4c3c3f2beedf4e2bd7155d2bcb8b432b7184b72b2494062b1bce772b01f2b02af2c4302ad5ad652ac5932f2aa348102a89d7752a8622472a5d00162a308d442997679d2985639e295e0f3d29505472292854af28e89d9728b2c47e286c989e285418c6
  | 6, 6 => 0x3f935aae3f87017a3f74c0c03f6ea8d43f6c038c3f4917883f034fc03e6d0b043de644633ddfc8af3dad67f23d84cc7c3d806fdb3d5e67183d08bc943ca1941b3c817bb13c684fe33c620a063bf41f693b837db23b4be67b3b26e3883af0e2643ae6828e3ab062fa3a9aecac3a774c0e3a1becd93974de7a393f1d193929ae6638cec2a838c3da40383641773831c18637d98eaa37312ea136f28b4436ef63a236c10f7e368ff5df367a219d364288c1362c32b13628854436031181359599363565f67e34e45ad634d1eafc34834121346d30a73455a4d63453e6aa344a11db3416dfde340bd8a933e3d8e6339e7981338c162a338528d2337e33eb33404afe
  | 6, 7 => 0x526243fe524b666d51efd39d511ad98d50e3854c50d9598250762319505af9385048d67050055dfd4fefce324f285ca64f14fbba4eac33da4ea79c924e0b6f434d5153444c6eabc54c27c4594c0753eb4baabfc24b72dc004b09aaf14b0296324aed29f54ad8a2734aa476db4a91f3274a60462349ed3dd34964b0e84863f1984833a56a48117fcc47c0c29f479533c0473077da4721282c46f012cf46e37783466b41f346515d7845bf934e4579448c45059f7f435d3bd743558d4e42f425b042881c174273497a427103ca41cd7dfb41b079b74115dacf40f5b43640eb2f47403c040c403967e43ffb56173fe831973fdc6ee23fd93e383fbbda873f97ed56
  | 6, 8 => 0x68a8e51a67f5d3b86733c558671740ef67169b4a669a66ee66806d2966703e8c6508259a6458e15e63947e746387580c635fb0c06269d728625657df61e6d95360951392607730ca5fd7ad655f9602c05f468f1f5f39f8855ef428335ed0ebad5e6dd77f5e44e7d65dde136f5dd5550e5d433be85cf084665c20b15e5bea8bb55bc77c5f5b5de7bc5b2485135b1eb2105b16024b5af382715ae3ae4959ff859059cfea5258e8ebc058cf4bac58c83ffe58b256f05890789957f8792c57cdba94579c41fa576d46c5572fcb795717b1b456eb5165568354685638f571559bfd34557517f05499f1ec542d46a4538276bd537eb3c252fce17f529d1da55274e9ea
  | 6, 9 => 0x77e2ad1377b51cfd779a6735779503f676d09f70769c4ad2768488ff7667b054766662cd7661c11575c8e711759fdfd47592431f74ea5220749d434c743f715f737852837376d2f9722bdd5471f7b8437114ed4870c2c29d70b9d62d707ef2787045559b6f8291a16f68a8f26f28d3c26f0ba9586eecec586ed474c16ecf3f896e24aebf6e161bfb6d7fd8e86d7b6db16d67638b6d3e43856d3087496d0287cb6cd95cd96cd5b06c6cc322956c8cc20e6c51dd4f6c3b11846b79f9446b5083bc6b3bdbe16ad89b876accc91c6abcd1146abaf7bb6a8545926a4b7bf06a2e53c26a07e98669f2f7db69b3ac9d698e6419697727b96943954a693e6eb168d30059
  | 6, 10 => 0x918dac109005d4078f7e18138f02c7d98ec3fe5f8e6e1b518d7b46888d6a1adc8c73946b8c2e01a78bf2b8018ae671c58962d398895c27d9889489b0888c18128888fbf9887a276a87d6c0f48790154986fe622786b87d54869a38ba863b6c9f84f607af84d87cf284804aca844329cd841c790c83c69c6883ba103483a9cdb183a473e18385a2c98240d59b8220ad1981f678f680da0a9c80bf78d58004e7d7800005de7ee100397e9550807e65d4677d8732a77d7c7dee7d5922bd7d54edbf7b6e0d257b5f46bc7b529e277af2bceb7ab52bce7a7bf9367a0fe91179db81687996fa2e796b3b9a7919f915790d69ad78b7014a789804317824f90277edae4a
  | 6, 11 => 0xb30a704bb2ff0fa2b1654efbb05f1e5eafba51a3af3bd2ebae5393b1ae2b49dbadccdb56ad7f1edbacfdf5e8accec165ac62ef1fabf82728aaa17fccaa2c6586aa04a9bdaa01d5e7a9cd2170a9c38537a9ac75aea936d616a68f8eaca6803e97a6127424a55b5783a552c2cca4ddbc94a4cf0835a44986f4a34bd1d0a2d4094da201012fa15a58c9a0fb7237a0ef4fc09f32eab19e3191859e2bcdb69dd14e5a9d421df69ce153349cdaad849c622a9b9be6cbe29b36c95f9af567769a74a6199a1a0fca99b861cd985de25f9850fd3a98240952977f89549751ceee95e14ff995ac28b49490cfed9356ac8b93175f0292f10b2792ebd02492c910e4920ba95a
  | 6, 12 => 0xd5ebe509d564807ad3107709d30b50bbd2c7f4a1d1c02037d1afb431d13f9c11d0f21361d05c7f43d044c45acfa96af8cf565502cf3fbc8ece6b6857cdbcf1ddcccf409fcc62d395cc28c27fcb97422dcb602ee6ca4f714aca1df584c976ebe2c7ee83f6c7e87b62c778adf1c754b8efc6f74f8dc5fe531fc492de79c3e278c5c3c36986c3411221c1cf7ba8c0decc53c0bf3e87c0a72d7bc052285ac018c5b1bf9ffb79bde3084dbddd2c5ebdbc809cbd46e104bd309fe6bc20931fbc199625bb200349bb017893ba5b5d69b9c94369b99725b8b979ce98b96eab58b8d5cecab87e5628b7f2b472b7a99a54b60a3f3eb5723a0ab4859b74b44dda2fb402f6e8
  | 6, 13 => 0xfff3d0caff37c961fead69c2fca4a13efb794f4af8e5e997f7eaea60f62e8551f5c3aba6f4dec19af4c769e9f25e5b7af23301f9f0e90db4ee816b19ec3c358de9b5cd74e9748b68e6c2374ae5f3e848e3bb361ee31b1399e1f63207e1405d46e0b598fce0509324df7b3545df7039d4de5f7c38dc7f1884dbc21efadb64c3dddb0f7292da8a6471da0e5e0dd9f565a6d8b64b74d86a267ad7608313d7115c4bd6f9e665
  | 7, 0 => 0x26a774c0268a621025af7f70255d9fe024f54880243d564023f7e800226fbe7022222ff021b373c021949ec02190f61020cb12901ed8cb501e8dd6a01e619fc01e506ec01e37cfc01d2172f01bf4a0b01a6828b01a5e5a8018dffeb018109c40171b9bb01502192014f6f88013d657b0136478f010544be010499e10103732400faaf6d00f8b18000eefbb800eea23000ea394e00e7a8b100cbc76400c954b900be92c000b171f900a3763f00a0b22d009cdd80009bc3e600907dd6008edb64008cc7b5008ada3c007f6143007d96da007b755a007a45e9006541cd0064f36b00525c410041af880034e1d0003145370015b29a00155f3d0013ac6400042184
  | 7, 1 => 0x4f6948f04f5517704f2f8a404e4986f04e43e7504ca2e9e04b7c78404b51a110498665a0493a7ae048f5f440488211b048192a0047d8a8e047b8a9204737d63045c62720456a4ca044d846b0446fb420446973f0438f608041e51f0040e8758040767e603fd6f9c03f2015c03ed812803ec624003d840bd03d4fe2403bc297703aaa67303792b22032bc1d2031c56200318244b03116c550308ecda0305e4bb02fb8bb002f9471402e15b1102e0d72502de19ac02da568002d3d10a02bfd83302bf8b0402bc0a1f02b70c2602b25fb802b0056402a40dc002a22b64029cc84c029398f20292c4c4028cef29028352660283212e02814a43027a5ab7026b254b
  | 7, 2 => 0x7d410cf07d0802207bad50f07b1c1f107a7377f079e96d207748d7d07748408075fbc7d0751ce2a073fb37b0733726107315c3b072e8ac6072d80ed07266132071cd14e071808e50702182706ff5c4106fd39a706f9cbcc06f7b4ec06f40eb106f2817c06edbc7106d838f606d72dc806d20f9506c9900306b9292806aad318069654510683fd7f067c6edb0679565b065a61ea064c3b8006207637061f30fb061d67d60603b2f705ff44ea05f4610a05dfacf205a8eab6058814a405816a16057bf10b056bbdc6055ac9e905537f2a054925210544403a054304ae05390e1305310eae0531077105177b53050ab4c10507284604fe32e004f9bffb04f87d79
  | 7, 3 => 0xac6b2530aadeaa40aa826b50a9cfc110a836c9a0a6f96580a6827b10a5aaef20a3d7e0b0a12f0b70a0baef50a05477909e1396809d8604c09d1d22f09cd127d09ccc47409afebd709a34d13099fc9fa099fbe8709989f680990b507098a3fd10988705309835dbf096f5fa4096e53cb096d0235095a107109340b2e092dc90f09287412091285e70905c94c0904d7b5090494e208f98d5a08dc951f08db55fb08d7d66a08bed653089accb90890b2360874d1020871843c08713978086f44e5086e6b1c085ff21d085a3fe20857f7390855b9c908520083084939b50837cbc208378762082aa2e60821b728081cb7ba081b40aa0816ff150810217908005bc4
  | 7, 4 => 0xd4553a30d1c5a4d0ce46cf40cde8d7b0cd94f770cd909e20cd8c5150cca6cfe0cb929210cb89c8a0cb2f9240cafac500cab3dc80ca77f810ca690100c95eade0c8dcd840c8b20b80c898b090c7c77510c6af00c0c6ab5870c4f25990c4e7ef00c4cd1d30c49c79f0c459f9f0c39b5e40c350b900c3226360c261a120c1c7a2d0c05ae270bf3d5ce0bf1959c0bdeebab0bc3b80e0bc321380bbdfb7b0bbd7bfd0baaab5e0ba6c5230ba2782e0b932c750b92beed0b917e7d0b82a3780b7ad5950b7a50fd0b6d53100b67a73c0b570c2b0b51889d0b4cd7250b4b33b30b4090410b22276d0b1ce8120b0bbc910b0927270b079f7b0af430030ae2162a0ace962d
  | 7, 5 => 0x1041ad53103dfc1810186b81100ad71e100119160fffa1ab0ff9f2a50ff714980fef2a140fe9a11f0fe9608b0fdcf07c0fdcdb6c0fbb176c0fb059c40fac08c80fa140430f9c326a0f8840340f84ea7d0f64a5190f5b46420f5895830f46f0fd0f30efb70f309f850ef273e60edd472e0ed509ae0ed31dca0ec9ac860ec008890e9fe46f0e9c468b0e91ab690e86b37f0e8419fc0e70651e0e60a92c0e5e3b370e5b89b40e4ea43f0e365d520e1f319e0e1cd3b70e18f6820e16c4f40e11011f0e0fe4660df0ae840de9bd930dddbff00dd7b6300dc4450d0dbafa3c0dacd3290da772740d982d380d86288d0d7fb2d80d771ddc0d6c9e960d4adaa90d457ff6
  | 7, 6 => 0x14256a2b1414cfcc140c376f1403d22c13c9120513c0ab4913b1b4ad13ab9556139fa833139742621364b2d113614773135716f01344fc47132ac91c1328635e130ee18913028afb12fe9dbc12f4a31712f3f93912b6165112b3ec1412a705cf129821a112953dfe128dc52d12659c9c125bb3da12561a2712522ca6124bc45c123a4fb4121faa5212114e22120d5dcd1202f31611fadcc711c625cf11c0cbaf11ad3f4c11a13ed8116f5101116f4a78114be8fc114af616114819791126b0091120a8371112df53110cba15110702791106aa9110e30f9910d6582410d5d98410c1423610ae53ce10a1f5691084312910665c361061b4e2105f62ea104eab51
  | 7, 7 => 0x171948b01715efa91714e1f91708fcdc1706451516fdb2df16f70b6516efc4a416eca78516e08d7f16cb37ea16c8c8b316c0105216a7b0cb169b79bb169692a2168a68321684f68216781160167692fe166dfb481665e4ec1665af5b16657b2e16540784164f8fa81648d9e91644f00e162954da1622b703161dfb811613474f1603c3f615cf8ad215ba7a4e1596281a158b18c8158782661585ef731576ea8b157558b0156a250015611a8e155ca86115550a3e15546181152a1e791515948e14f536a514e55cf314daa2bd14d6fafe14bd5d3014baf54b149cd2a31483732514754cbb147454f4145e2aaf14520ff9144aa5441448c68e143f00b614359baa
  | 7, 8 => 0x1a9790ec1a8b0fe41a88861a1a76fa531a6281e31a5c3b921a502f131a4964e21a38221a1a3515ad1a2d72c41a1b7cb41a06f0a319ffc2d619faf43c19d6546219cfee0619ca9bfd19a25baf1996a737196360271944179d19069f7d18feccc318fa9b3818f8a8c318f16ac918e44b5618dc1faa18d8828018c3efc018bd80ef18b6ae5318982c0918872e1c18783259187036001870017e186418b918535442184c74e61841c01d183428a6181eb6c7181acef31819c05a18181ba61805c4fb17e25a1c17dcef1217cf704717c6cb9017c0290517ba5a5917b8bb6e17923a781788749c1777eca4176df43817615f54173bccc0173908391733031b171fd82c
  | 7, 9 => 0x1db4e0241d9c89571d94f85c1d80775c1d7e5eb91d68e4571d5efd0f1d581ebb1d41f20c1d245a4d1d226cfd1d1f871a1d106e2e1d07c7bd1d03954b1cff68511cf740101ce2e0161ccd878f1cc873bf1cb86b5d1ca506ef1c8b398a1c7b77dd1c7adbbe1c76a7991c5f03ed1c4d13451c48e1011c46888c1c45e4f21c43397a1c3758c11c2661911c2489f41c1113b81c0b4f501c026ab61bfec5091bf9c2081bf527291bd499131bb853751ba1bc251b9ad9041b99a0e71b86d2ce1b70b9571b6e64de1b6dba2e1b5d803e1b4537bf1b37b76d1b1e824e1b0589551b03548f1b010e4f1b00cab71aee69b21ae843e41ae1b0f01ad01e401ac2c1361aae6de5
  | 7, 10 => 0x212c8b3e210ea7b62108ca1a20fcc18c20fb165a20f769ed20dd009720d7380e20cfa8e620bf51d120bae09f20b9e73420a33574209d547b2096fea52088659c2083fdbb207d839b2074070d20623182205427ff20500f252037f0fc202c0828202a7214200239281fffb7a01ff9bb161ff300851ff2a57f1feb28791fddb5001fb37b9f1f9bb2c51f95ec7d1f7c54151f73b4571f6e28fd1f6b399a1f54b7f31f4b7a021f34475f1f2284e41f1e0f851f06c4b11ee8ce8e1ee563431edea11b1ed9398f1ed15b0f1ebdf5921eae43991e97c2011e96cd2a1e849e3b1e7f124f1e7e23a81e64ced71e5578441e516f9f1e1fef301dd77fef1dd14f891dc3db96
  | 7, 11 => 0x24e3d36a24e00fc124df1a5a24d970d424d59e8224cf80c824c6d9c624b55bef247776dc2463d1a82454537b243c3b42242e5df92421b6982400c3ed23f3873023d27f4e23c7e26c23c064b223a466cc239114f12384644e237aa631236461f923555b542340faa5233104e92318e8da22ff365122fd1e6722f860bf22e8093e22e6fbdc22e328b822e325a922d5295422d0137722cfb9a622a7b9e322676c6722516f7a223f73eb223c8a66222d3428221e3233221a023d2208278921f9c88121dd453021c9efe121c17abd21c12bec21bda82521bb002221ba39b021b9d32c21b77d6221b2ef8321b25eca216b2504214a4460213c800421384d3b213067be
  | 7, 12 => 0x27d66dfd27d2cb9a27d102f327baaddd27b0a29227845bb927786e642777b75027715261276f7c152762f4662755c1622751ea7d274aaff92742d8f52736ec3a273187e7272d1c1a27265cd7270d5c9126fe776326f8e2b226f1c6c026f139e926e6a58a26d9bcb926cea64226c3f70226bae01826b789ca26b710bd26a82c8f26a7b04a2698edef268be5d726662515265a5003265a3cd2264503c6261d68bb261415582613822a25f5a9a325e35af425db37ff25d7b93e25cd9aa125c83d8f25c2981025c17ad525a9924525a5031525a28892258f1219257f2ca9257b964725791d062537c9632535ed932531f6ba25215abc2515adc9250dbd8724ee6787
  | 7, 13 => 0x2bdf78b42bb5e0c02b90cca22b6ef8b82b57ce622b3282cc2b30c47f2b260d2c2b159b4b2af61a052ae17c982ac9df752ac5932f2ac42a562ac06a872aa281c62a9cc4a62a89d7752a60c29a2a5d00162a4d9c3c2a433e622a4314022a3447e429fe6a2229ed30b129d65c5229c92b9a29c1faec29c0704429bb99b129b0f9b32982c0d2297dde6d296cb34f29678026292f6bd929257eef291f172c290ed39028f2e0a428e29e7328da400628d8954828c8375c28c7ebd528bbbb3128b2c47e28b194d028b09585286216b7286168af2858ae65285418c62851300828464c442836bf09283410b828254d65281f0bcb2806e2f127ff659d27fc672027d91cf3
  | 7, 14 => 0x2fa0c1472f8fc6a62f8e9d3a2f8dabd62f8c2fd52f8c11782f7e6fcc2f77ae692f7718a52f719f702f4b2dd72f457ea42f453cff2f301b742f26ff7d2efe4d352ed235162ec3ab682eb88c552ea740722e6cc6ec2e6c46802e6a6a842e5863122e5069732e4bf7a62e3f4a732e3385ae2e304de22e2f11cc2e0fcdc42e05ccb22df055962de3caed2dd3c8512dcf20742dcb93d02db8c34c2daf22632da183d42d748b3d2d4c329c2d3b0e682d27b5b32d2716a42d14d4b32d1443d52d1149f82cf4aa382ce88d6e2cda05082cd707e02cbffd422cac44102c9acdc62c823ffe2c743c022c6176962c30ce3a2c21641c2c1a75722bf660d22bf2650a2bed5190
  | 7, 15 => 0x349238ea348b5cbc347d368b34239a7c34116a8b340bd8a93409a554340893333405753e34037c7f3401cbd433fb336733edbfee339a8d0e338c5f033386141b3385d3e7338528d2337da8bd3305d68c32ecb12032ecae4b32eb7d2d32e165fd32bb79af32b9cb84329f170c3299fbb23258233e323ca392323b6c07322c4141322492f63212461431f45e5831c4eb1231a7b5d2318b762d31873819317b3dc53168f43131606c40315c66b33155ef14314ce8d9314490883121404831208a983120791c310f733f30b0aad43091e6c3308ca9f23086b2873072ceba303c236c3023699530235f503009ccf62ff3fa672fe991c22fe6b9602fb8c6fa2faae3f2
  | 7, 16 => 0x382b570e3829cd7038283902381313fd37d7ed5a37d6154537a7ca6d37a11fdf37991bae37833084377fcaaa377fa6e4376bcb31376ade073765664237638ff63762d112375942f93742d69137411946372142c937164a583715343b3705914c36f28b4436da773d36b8785636a5949036a3fab136a148bf365ea1ea362e3d21362ccdae360654ef3601411435ff6a3f35fd882035f166f535ef587d35d4a7fa35ca449e35c0aaf135a8530b35a6538535751f713573c4ae356aff323565f67e3562e3e13553a4e6353ab4fd353249373518d50835169cac350b2148350110da34f6f3dd34e742fc34cfe53634c23b9b34b41ac334b26bae349a46fb34949659
  | 7, 17 => 0x3c684fe33c45deec3c2e9c193c1079993c04396b3bea74b33be678eb3be10de13bc20b333b93e77b3b9069483b5d027f3b3d27083b3667c53b332a7f3b2d574c3b1e41d03b1a210d3b13607c3b1024e93b0e82513b035b9f3b01d1ae3afc43713aef56e23ae6d8113ae66cd23ad4d5a13ace8fb93aa302333a8577263a7e3be03a6999fd3a5ddb043a3752433a1fa28f3a1a90623a143acd3a05b49139ecf18939c04007398f3797398ba1353988515939762b523971938e396f5a7d393bfba9393165aa393058f439294fe23910cc1d3908fae138f701c438ec120238e97bc238dc582f38bda45c389b8a4b38848e50387c1ea4385f3601384b9fd5382c96d4
  | 7, 18 => 0x41427e104124dfa14115542940e0c0fe40cde96c40c4ef4740b3a4e2408c8d18407b7e0d4079203e40759e8e40390de84030d846402a8060401773314001c3e33fe321cf3fe1bede3f9e69743f8043b63f7f2ab83f6608203f5cab253f3efd8c3f0d7e4c3f03c36d3ef905403eed79a03ee5e1fe3edd60743ec9ea7e3ec8f9d63eb873363eafbaa83eaad6813e9bed6a3e615a463e50cd613e4580d43e139bf63df7d1833dd1cbaa3dbdfdd03db5d6ae3da466be3d8755883d45b9763d433c643d4256af3d2771f13d2755443d1bde073d02eb923cfeda7a3ceeb7dc3ce89d473cd7f6c33cd276013cd08d8c3cc19fbe3c9ec9553c9d5c203c8bf73e3c702ccb
  | 7, 19 => 0x44cd62e044cadc1244b9079f44b5e63744b17f5144a3a8334491fa42444f15d0443026f7442cec94441947ce440ccce944099d1644057e6c43fca71443f90ea943f6c44e43dd5b5343d3a64a43bbbcbc43bab7e143b9af5243b615d1439fd1944362e9a4434ac023433985df4330e04143282edc4313630f430fa7a443092e2c42ddae8442c627fa42bd913a42b63f0b42b566ed42af8d904292fe1c428e0f93427e11ea4273497a426c1777424a09d742450ee142363693423618cd4224e3354216d247420e290c42094fdc42079a7441fa5cfa41f1722941d0a09841ae603641a67ea9419bc9b34198342f4184962b417afc0b415c3d8a414a02f541433236
  | 7, 20 => 0x4900434848f003e448e8dd0f48e58e0f48dc977c48dc7eeb48d85e7c48c1d6c04890e665487dae4e487cdc38486f74b24864a5d748600a03483c7c114824c475481c4ce34819b04248177ca14812a68148082ab447e1dddc47e02af147c76dca47adb10947a35c46479bde4e479b25cb4795ded5479533c047846ebb476ccdbb47634a08475ceecb473072a7470d89a5470a5e394706398a46fa42f646e3778346e364f546d1d00546bf479546925acc468f3bb5468d2df5466e6a63466a6e744668cac946563946462356c94622510245f5aed245f554f545b6f82b45aba4d7459b38b045928ce6451e5385451764f344f5d1c844f524bb44d9891744d04b24
  | 7, 21 => 0x5098580a508fdd89508af7cf50785ad1503f51d3502b86ba50205f0d4fc818c14fb964ef4fa6a2fd4f9dbd354f9925b24f96f2824f6876ca4f5737d34f348ae34f2daaa14f202fd74f15eade4eed19214ee098e24e9eea624e475d314e09f6814dec0dce4dd8093e4dc2ee954d79078f4d764c2c4d755df64d6ed9f04d5efd5d4d116b4a4ce662a14ca9abb64c381b9d4bea351c4bde89bd4bb21fc24b938ac64b7bd61f4b5fac224b2ba5ec4b0f71504b0296324a98e9b74a6b98914a6981ad4a5b40004a14242c49ef0be249e4b2e849e20a7b49bc77cf4990b93b498d2674498477174983f6604950e94c494525e54944cd4c4923836e4920a56b49163bbf
  | 7, 22 => 0x5669901556623aa556239c1256195aca560112aa55bbebaf55bacb5555ab58fc55ab0c0c55a6c46a559bfd34556c5a2c55471ab75540755455351997551fb625551aef115512676654db43c254b1339254860e2354738d1d547254e054277e1f540d7b0353ed228a53e68c2353dea24353c689e653ab206a539f7b7753904ea4535bbfef5334714852ebd9dd52d1c26552b0ed7e52b07f5b52abf85852775a895272a2fb526fc4ee526db57e52404d9252383b4852290a1a5223fe4c52167c435214e2c0520eb45d520b9a115209f1e552074b3f51e87ed551daad5151cb6f56516f0fec514273be5138b8df513691f150ff8e4350ddfc3550cb13cc50c04682
  | 7, 23 => 0x5c92a4655c7cc4655c78732c5c2c14285be931f85bcb7ca05bc77c5f5bc337ab5bb7dc305ba820515b8ba3d25b7912ff5b65c5e45b5a55dd5b589e045b2984f85b25377c5b2184905b1d94935b1a69275af376625aa1ec355a83ffaa5a77a1e55a73a4235a5ebaad5a5b0a725a1e86285a14a3d159ff445f59da522159c9e3a659b8ddb9594be89d593b844c59290fef591b076059052fa958fe24d158fdd2a1588a6713588786e5587cb7205858b9b8584b6e0a580cb2025809781357fc3e9557da5293577778f85774127b57577f2c57501201573fb177573300d4571b7f85570f1ef857019d8656bf987e56ad5f8456a335db569e1a81569d0a8c56902b24
  | 7, 24 => 0x62daac5b62cd66ff62b19c8c62b0a15262aec38762a5015f62754d326263d8cf62582fe1625657df6250568362203d57620cdb2861ffadf261fd07e961f54b7061f5046b61ee02d061663142610fa9b5610ee11460c2bff260b8eadb609a5681609616fe6084a8a06072095a6035bf706019f4fd600b9b2a5ffe47cc5ff41b955fc788ba5f891e845f4a6aa25f4934615f2915255f1a2dd15f01d8355eef57ef5ee97c005edb78865eb4fb835e844aff5e769f6a5e72725e5e68630e5e38539e5e13895a5dcc1d1f5d6fcb7c5d6028415d5447e15d4e31f25d4b18105d49d7bd5d49a3145d3606c15d2e0d4a5d142f615d03224d5ce548f85cd898555cad870c
  | 7, 25 => 0x699f4eeb699635aa6971ce00692fc113692d36a6692272546921bacf6917d73a69126681690c185268d23f6568c2ed6968b63cc6688d4e3a68892cc768825fce687cc38a6807072b67fd2d7867e1e88f67df8d0b67c61b226752212a674b930d6733c55867258b05671c2dae6702313166f44f3d66e1cd5366dec946667dc06c66739c736666ebd0665de6d56647bb08664092c26638973165ce0baa65b37d9b65ae2bc0657f1ada657039bd65469cdf653e93786535f026650f993164f9eb45648d9a28644fa76a6446c05d6432ea0664057ba263f191c263e2d36c63b5305a63b0392963a5120f6393e5326352df296341e1be63114dc562fd240f62e2a72d
  | 7, 26 => 0x70d9f96170b8939070b42f1d709cc91d706905ec7056b1f1703b4fa670203d43701a342a6fed3b936fe7ff576fc4e2f26f9279496f4904876f2fb31c6f28d3c26ef6459b6eef6bc86e87acd36e3c030b6e1cfcb16e08817a6de66e086da30a366d99f84e6d8497fc6d50cd9a6d4fa96e6d2a1aa26cd95cd96ccd16026cc322956c9b781d6c68c4a66c3b11846c33f0966c1346446bff8a0c6b99009a6b8e92ae6b79f9446b6d48a16b4d306b6b4495b36b409c2b6b2df6ee6b2a45266b1598716b11a8746b0d10986ab430126aae84546a94bd9c6a8d34346a8545926a4fc6c86a4f1e536a488e926a1d4d2369f63c3269dba4bc69d5a07969bb16fa69aecc6e
  | 7, 27 => 0x778d1451772441b17722684b771977c776ed4d7876da1b2976ac0f087697b23d7680c845767b7a467673e3bd7667b054763c5a177630af0a75fb788475f66fcf75e754c775c8a23175a7f1af759fdfd47592431f758d22bb757a041c754e67327517eafc74aa616f7483a21a747c256d746aa0927469858274429073742d247d74286fff74264e25741da272741c99447411f06b73bf21ca73918ee87384de45735c4322732dd8eb7321ad0772f2ebd472e0de3d72dc416072c17ae072a5b06d72a5619c7298cc5f72823ad1727e670b726980677260ef9a725f69b67223f27671ed5b7771aa424071899346716452cf715fea9b71343ed57130a93e71070f2d
  | 7, 28 => 0x7ffa0e0d7fde3cb57fa6921d7f44cb727f3f57d77f3e01dc7f29564b7f1814e27f13f6df7f019bbb7ec339db7e7231b17e6ea11d7e6562347e5f29417e5ca0b27e1793c07de3cf6c7dc9ca037dbd8c4d7db686687d8f9bfa7d8ea8397cf06ee27cb295bb7c2804777c2115a97bf37d6e7bf289a77be0041f7b8dcbb17b7bfaa77b6e0d257b6a57f77b5b9dfb7b57e5e07b51006c7b43d0467b2c462c7b045a2b7ae787927a8eaf627a79dfa37a147f6f7a0a2c7879e827f479e59b6e79d661ea79cee70579c6d42379ad3ffe7996fa2e796a5402790d69ad78b7014a788deb47783ae31c781151ca7801448377f2ec7f77e2ad1377d5fc7077c6165077aed68b
  | 7, 29 => 0x893a267a88e498d188da72bb88d2960d88babc0388a8abdb886e054b886694fa883d2f6b88333db387e9c6fc87d6c0f487d358e787d173f387a5452e878959ae877ad4d8876dd5118726be7187217dd7870d12af86ff50dd86f3490d86d185ce86c6df0986b5bb5b86b56c8a867a06b5864ebbad860086ff85cfc45885be5708852eef6184f1782e84c0973684af715784adbec684a7bcb6844845028428f0638392b5bc838834fd8385a2c98352b9e6833fbe0a833f8ea2833c58ee833a2ba6830281a982eb0ba0829e8205823bc36081f8f40c81e3fa838141ba42813fec9d813a2590810355ba80e967c78095f468807aae46804dc97a8045e6c480007a77
  | 7, 30 => 0x91179ab8910079d090ff94c590ff92e090f7699b90ed963390c044cb90540153905068de90440f1e9033605e90328713901dc02b8fd250968f7e18138f5adeec8f4c3b258f491c3f8f487ae18f273c118ef792808ee8cacd8ec6ebbb8eac1df28e9f1b168e7ae89c8e7610fb8e164e8d8e0d57338e0ba7a18e07d8908dfb9b338df0b29d8dae84ad8d2b7f968ce448e78cdda4ac8cc70c388bf2b8018be7914f8bd44f2a8bbdd63b8ba579088b8bcf538b85e3618af8923e8af8707d8aed49b08acdf8c18a80db0a8a77bb428a6e6b168a2d21758a1a32f48a148ea48a01712c89fcd67b89bf0f6189b090bd89b0122989a922fd8960defc894820e989445087
  | 7, 31 => 0x9a8b0b789a8228699a74eeeb9a523c5d9a09dc9999ecc2d199ecbe6c9939026799281d5c991b421d9880c09c986c5a2998290e1f98188cef97fc108097f7fcbe97e3a19197e01a2897d089bf97a010ec9795dc0e9795adb79776907c97543efe9727836c96de949a96d2e446966d9f369665d2e096629f61965c7bfb96515ad6963d9b1e9620f8679582c7eb953623ea94e7d2bd94e58c0f94cfca6794a44f3e948be687943f6e7594245c12941f556e93f80a8a93bf67f893b2eeb4938f1a8793749972936eb1ad936804ac9303a8259300d62192f76d0e92f6958a92ebd02492e81dc0929295e6923f7dfb922d64c2920fa2d891c38f1a919f838a9165c977
  | 7, 32 => 0xa8df0dd4a89e33d6a87b2d53a82c2df1a823a536a7f3a447a73e4a75a7140b2ea706a078a6fbdb12a6db1a34a69f9725a68f8eaca67bf92fa6521f5aa5b92fe5a51db1b5a50f9fb3a5077489a4a4ff7fa388c8fea3407852a338a8a0a316bcf8a2eb80efa29b9e5fa2901ae7a263132ba247f55aa2479f00a163de5ca15a58c9a0fb2b39a0a07d33a050919aa044cd759ffa9b3f9ff79c3d9fcaa0309fc2b9479f9093259ebc3eee9e530fa09e3d2c639dc396b99dc291779da60c0a9d9604fe9d66b7599d41422f9d0c19879cea7da99c545b119c3d37d69c28d8939be6cbe29be17ee19bbb68119b8adfc69b3699b89b1cc4449ae76fb69ad6e9f79a8ee9ff
  | 7, 33 => 0xbbb0caf2bb67e4a9ba609acaba4eacc6ba31753eb9c561ffb9760095b8eb7eaeb8a345d6b89ef85ab89b456eb87fc1adb860051db6fb8bddb698137eb5db7aecb5d517a8b582860ab5723a0ab52d44f1b4d39829b4b99d91b439941db422e520b405b0beb3cdd3c6b3348c33b2ec623db2d69f5db29ece5cb29a640fb2959d62b27fb38db150028ab14caccbb0dc888aafbd8756afac4826af984022af7c75afaf31298daf27962baeb052cfae9ef4edae32e05fada34367ad9a1febad91fbb3ad7f1edbad56bedcad522ebbacb24808ac52f0caac421d6cac08bac3aba150e3ab8ec353ab869b6aaae89aceaa5f34a4aa5a98e5aa1b0922a99e4807a8f596fd
  | 7, 34 => 0xd1129fe2d0d60400d08457f7d03b3bbed01f714bcf2742d6cf06f2c9ce62a5f3ce5eb7b4ce4d6415cda32d56cd835ae7cc99a3dccc411e85cc1b32a1cbea1d93cbe9f130cbe8b40dcbb4ab0fcb602ee6cb158c58c9ca948ac9080443c8930c3bc853d9e3c76e91bbc739478cc6d17ebdc6c0b570c6bed12ec68c275fc5cc29e9c5c92b89c5043f3bc4b73b69c4067542c3f9c49fc35b5257c337cf9ec28d017ac25c889ac2300e6cc21af758c208121ac1e1f063c1cfb664c1b3ebf1c19d6755c140c0acc0fb3b4ec09185f4c04727ddbfb673d4bf85a773bf76d09dbf75411fbe88a1f2be14175fbd921ce9bd489ae2bcca363cbc3f8479bc34b96cbbe30458
  | 7, 35 => 0xe6a3692ae647d5c5e5f3e848e5643145e4ddfd16e4da29cae4d1ffa3e44b46ace3dacb3ae373db8fe2dd15c7e2b79d4de12e1064e0f45eaadf89ad0fdf0283b0dec2d563de4e508cddd75ecfddbf5b81dca31729dbb32933db504aeedb34807bdaeb1dfedaca22f0da9c324dda6d22d5da6cc663da6a2fc0d9bea86bd98d5796d978582fd7e3b625d7a90bacd78e404dd784be06d7754d77d751eba7d730ab5bd6f1729ed69e82ded5d3df38d5a6efddd575595fd4ab4f4ad491f58dd45732cbd3fa8923d3f53b24d3e6b759d3d83f8fd37019f1d3664689d302ea15d30284e2d2e3acbcd26bba9ad267cafdd224224dd1a14370d19fec67d137823cd133d40c
  | 7, 36 => 0xff37c961fdd6b4d4fcf104b3fb2fe9dbf7ead628f7dc5e5ef7755991f5ad3c89f5017931f239c0c1f1cf666ff1290325f0b79403efecd2dceeefda6aeeb69a24ee7a3aaeee3a05a9ee35246dee0c525fedfa1e64edf86d1aedceb359ed1f3a66ec9c1ceae9e3ea26e9c22463e9181c4ce8c94032e747bfeee7052e17e6ced4c9
  | 8, 0 => 0x10d462a61076b06010393cbb0ffb030d0ff9f2a50fbdeff20fb059c40f9c326a0ec9c3680ec008890e6e97380e6e3a150de9bd930da772740d9637e90d892dac0d748aa80d740ce80d0fa9aa0cb07c4e0ca77f810c59d5360c4493970b473acf0af8cbb50ace962d0ab45d150a91bf5d0a2cca8209e00e2e098bdb82083964b0071808e506d838f60588c02d058814a4053ce8bc0532d67605170c0304ff9f4804e9472104e43e7504b7e814048192a003f5ba0d03ed812803b72f9103aaa673034ac337032bc1d202b4c0f50238cefb0237c3b5022c32a1021949ec02143f9401eeaa1901c6f25201afda19013d657b00e9be4f00907dd6006541cd00155f3d
  | 8, 1 => 0x205bc4ff200191ed1feb28791faa0ea91f3b04de1ed769c51e9020551e2002d71d7b6b3f1cff68511cbeabe71c76a7991bf9c2081beeeab01bceb2111ba79b161ba644c21b9ad9041b8a7a4f1ae843e41ad267ba1a689cc219ffc2d6194dcbcd1900822b18f8a8c318e1a58718d265f218c0174318b974831883ec151823486517fe170b17e25a1c17d5a97917c9b64d17c15bef17a5d5d217987f0b17127a7d16e504bc16c6bae016b05f9916a6587b156b5912156a2500155311a1151cba2b1500efb814fec8a214b6d46a1442295613fe153f13b7379d13b23fe41376544f13074ffe12ce6a6112c1648212a705cf121e8a5d120d5dcd114625ec10e30f99
  | 8, 2 => 0x34679175344072cf33aa9d2d32f4381e32e89cf531988376312d0e6e30a8fcb13064266f3030ef6730201c092fe6b9602f33858f2ee69f0c2e60da392df907bf2d748b3d2d4c329c2ce056142cae14ec2c3f46042c237b912b8a2a202b7c6c312b6af71d2b66e63d2b4f2caa2b34c16829e9c29b2940b91128f2e0a428c7ebd528bc49a728b194d0285aea7f2835d3fe282d024327d66dfd27d102f3276a0fb127411cd42728effc27271b27270e8df126bda9ca2686a10d2681bede25e44a58255ded5624d970d424b8ce8f24889eb72484c7d22438a18823c7e26c23a14f8a239b511d23603804233fcadf2323ea9a2317ff1c2211819021f9c88121ba39b0
  | 8, 3 => 0x551d2bb85512676654719f0c53ed228a53e1219f5371fdf452cb3c0052b2a2e65274c921522122d1516f0fec4eed19214eafffd84ea808994d667a244c70998e4bd04ad14ba934704a2eed2f49eb5d76494525e54857f5344831563a48205ad048082ab447fb7a11479bde4e479b25cb4744a3e34700d902466a6e7445f554f544f524bb44300de4441419764401565f436b3ef14354cf3a42932aed4285fd56419bc9b33fcf64653f21112f3f0a86993eafbaa83d290aac3c702ccb3c54f7343be678eb3b93e77b3b24d8603aae060f39fe40e6398097aa39407c38391ea4d838d7780f37a7ca6d379b19ca372142c935c232c6355cdc8534e5391834c34f6e
  | 8, 4 => 0x78df77ce781151ca77d5fc70773ca9997603cd1c75c8091a74698582742363e2730fe8f872a5619c704479d8703ae8c7701f1e546f7999ca6f269ca06ebe09d96e7570296dae97246d2a1aa26bb9d61e6ba6c1456b9e0bab6b194b5d6acbedc96a5c657868c5674667e1e88f674b930d6709e0cc67023131665e8972663897316595bc1b650b09b0641068a1634a32006313032d630ffa8d62daac5b62a5015f622c4f2961c745495f7e66425f44a11d5f0109675e38539e5dcc1d1f5dcbde355d7011535c56fd645be8d4a15babe93c5a83ffaa59d10b8c58ebd7ef588b6d2f57fc3e955774127b572e3e32570d3a705698e20d566958815653f100563ca1b2
  | 8, 5 => 0xa2eb80efa2479f00a09c642da060b95fa044eeec9f9093259f6618509f4a4ddd9ebc3eee9eaf8e4b9e43d6f19a22a81099bd32fe97f7fcbe97bde8cd9776907c97543efe954d4f9e94e58c0f94a96dd1932e3f87929295e691a9a0af91a924f790ff94c590f7699b8e3995008e0ba7a18be6075e8bb90b5188e40b208858299585db298d84f1782e84e4c78b8496b6ac8462f87783da7843833c58ee827ee2af8211935f81db4c548122c2dc80cb2c6b802f6387801451247f57060e7f3b3b9b7ed5d0707ec4053e7e9a9b157e828af87ddb2f617d99328c7ccf986f7cada35f7c9379067c2804777b8b250d7af622127ac6b4657a76c0de7a5af66b79c6d423
  | 8, 6 => 0xff2eff09fb6b12eef714cd99f287e75ef2498b45f063435bee566b32e70cdb23e7052e17e700b7d5e617fbb3e44cf90de44b46ace42f7c39e3cc5370e3c27ac8e101f5dbde6c144dde0fb546dbdcc7eeda6a2fc0d78e404dd4f7183ad3da06b6d224224dd03b3bbed01f714bcf901e5fcd22cbe9cc7ba363c8930c3bc7f1f3c0c7d28bcac75faff6c68c275fc3d21345c2c05dbdc28e77f0c22b4eedc21af758c0d09c6bc04727ddc03a773ac01eacc7bed18e99be14175fbcfed421ba50673fba419687b40048dbb3348c33aeb052cfaa8fad61aa236c94a9e4260ca9265daba8f596fda6508fdca5719624a3674799a32565b5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x324c8208
  | 5, 0 => 0xc91080000000000a0000000000300050105203000324c82080004350c2010000000a10a000420c120a000324c8208000000061080000010d1050004350c2000000000000200000000001000000061080000000210a10d430853000000000000a000324c820a0000010d1050000000210a0000000000a000324c8208000324c820800050105203000000061090000000210a000000851000000000e1080000000e1090000000610800000002109000000000080004350c2000000010d10500000000009000501052040000000a1090000000a10900000000000000000021090004350c2000000010510400040040201000000021080000000a10a000000021090005010520300030040202000400402010000000e10900050105204
  | 6, 0 => 0x1001020000210400000003000000030001210400000009000000060000000800100104000021090010d10000000008000c0102000061090000a101000061080010010400012101000000040000210a000121020000a104000061040000610800000009000061040000e10400085100000000090000000100000000000c810a000021000000000300000006000121020008110a000000070000610a000061030010010300012101000000030000610200002109000021000000000040040201000000050000a101001001040000a109000121020000a1090000610121402200048852000000e10900000001000000040000a10800000009000021020000e10a
  | 6, 1 => 0x610000000003000061020000a102000061040000a10300002109001001044350c2000000e1000000610a0000210800000006000021090000000100000009000021000000000500100104000021000000a109000121000000000400006108000061040000e101000c01010000e102000000064350c20000012100000061040010d1050000e103000061030000a10a000021000000000a00006102000021030000a10100000008000121010000000a000000000000a10a0000e108000061080000e1000000a1020000000300002100000000080000a1090000e100000000090000610300002103000000000000a108001001020000a10a000000060000e109
  | 6, 2 => 0x61040000a108000021090000000a000021000000000000000002000000020000a102000121004350c2000000e10a0000000a000000040000000800000003001001020000e100000000060001210200100104000061080000e1090000a101000000090000210a0000a10800000007058852000000a103000000000010d100324c8209520c12030000e1094004020200002100000000000000a102000401020000a104000000080000e1010000a1020010d100000000030000610200000001000000050000a10300006108000021000000a10900012103001001020000e1000000000700000007000121020000210900000003000061090000a10900000003
  | 6, 3 => 0xe1040000210000002100000000000000610a0000000904885200000021090000e108000000000000000a00000004000000000000a10400002100000021000000a1040000000600000004000000010000e1000000610800012100300402010000e1000000a103000801020000000800012104000000000000a102000121000000000a0000e10800000004501052030010010600105104000121000000e1000000e102000000000000a1040000000400000009000061080000a103000061080000e100000121010000000a00000003000000040000000700012101000061000001210000012102000021000000210000000000000000070000000300000002
  | 6, 4 => 0x6100000061080000210000040101000021030000000a00000004000061000000a1080000a1090000000800000005000021080000a10a0000210a50105203000121000000e1020000210800100103001001030000a10800002103000021080000a101000061080000e1000000000900006108000021000000210000000000000000030001210000012101000000030000a1080000000600002103001001040000e1080000000a00006104000000070000000a000000050000e103000061030000000500002100001001010000e1020000210a00006109000c0101000000020000a10800000008324c820900000003000000070000000a0001210400000002
  | 6, 5 => 0x21000000000a0000e1080000e10000100104000021000000000400000001000121020000210800006109000000050000e1080000000300002104000121000000e1080000210100100103000121000000000500002108000000070000000400006102000061080000000300012100000021000010010300000004000021080000000000000001000121000000e1080000000750105203000000030000a10800085100000000000000e10000012100000c01020000610200000006000000090000a1080000a10000002100000061000000a10800012100000061090000e100000021040000000800000003001001030000610900006100000061010000e100
  | 6, 6 => 0x6102000021040000000300012100000000060000000a00000005000121000000a1010000a1080000000a0000000000000003000061080000a1040000a1080010d10500000001000000080000210000002100000000070000e104000061020000a108001001040000610a00100103000121000000a10100002109000021080000a1030000e1080000210800002103000000060000610a00006100001001040000610000100101000061080000a10300000008000121000000a102001001040000e1010000610100000006000021000000000a0000a1040000a1010000210400002103000000000000e1000000e1020000a1010000000000002103000c9108
  | 6, 7 => 0x100104000000080000a1080000000700000003000061030000a103000121020000e1000000e109000061030000210800000000058852000000a109000021080010d1050000e1090008010200000009000000060000210a00006108000061000000e1000000610a0000000400012100000000070000210900100101000061080000210300100104001001030000000000006101000121000000210a001051030000e1010000000a000121000000a1010000610a0000e1000000a108000021090000000300012104000021000000000a0000610a0000e102324c82080000a1080010d1000000000600000007000000010000e100000061030000610400000007
  | 6, 8 => 0x90000000200085100000000040010c1000000610300100104000c910a0000610a0000e1000000000a00002100000000064350c2010000000400006103300402020000000700002100000000050000e10300006102000061040001210200002108000000060000000300000005000021090000a1020000610100002108300402010000a1030000a1030000000a0010010400002104000c910800000005000000000000a10800012100000061010000a104000000000001210100006103000000000000e100000021000000a108000021040000210a00012102000000010000000a0000e10900105104000000020001210000006103000000030010d101
  | 6, 9 => 0x2103000c91080000000700000008000061030000210000000001000021040000000a0000610200000001000000000000a103000061040000000a0000000700000005001001040000000500006108000000090010010400000005000000070000a10a0000210a00006100000000020000210800000003000000010000210a00000009000000010000e10a0000000a00002109000c8108000021080000000000006104000000030000210a0010010400000002000000000000a10a0000000a324c8208000061034350c2000000210900000003000021080000e103000000060000a101000061080000000a00002108000000060000000800002100
  | 6, 10 => 0x21000000210800000000000021030000e1000000000a000021080000a1030000e10000000004000000000000a10a00006100000061040000000a000c8108001001010001210100000000000061020000210800100103000000060000e108000000000000000a0000210800000002000000090000a10400100103000000050000210300000000000000000000000a000021040000210800000003000121040000210000006101000021030000000100002108000000090000000a0000a108000000000000000300000007000000030000a1020000a104000021000010d1050000000000006101000061020000610000000000000c81080000000a324c8208
  | 6, 11 => 0x121030000210800000007000061040010d105000061030000a10a0010010400002100000851000000610300002100001001030000000a000121000000210a0000000a001051040000e10000000003000061010000000300000000000061040000610100006101000000074350c20000006104000000000000a1030000e1000010d1000000000300000003214022004308520000000006501052030000610a000000020000000300002100324c820900000000000021030000610a0000a1010000e10300002108324c820a0000610300002108000000060000e108000021000000000800012100000061020000000600002108000000000000e1080000000a
  | 6, 12 => 0x300002100000000050000000300104106000000040000000a0000610200000006000000030000210a0010c100000021000000210000002100000000050000000000000008000021000000a104000000040000210000002100000c91080000210000000000000121030010510300000000000021000000000600000006000121000000210a0000210900002100000061020000000500002103000021030000a1030000610a0000e10000002108000021030000210000100103000000030000000a0000000600002100000000090000000a0010010400000001000121010000610300006102001001030000210000000001001001030010c10000000003
  | 6, 13 => 0x6108000121030010d1050010d1054348520000000006000061010010c1010010d1050000a101324c8208000021030010d1050000a101000061030000610300100103000021000000210000000001000000050000a101000000080000a1040000000700000003420c120a00002104000021000000210a000000050000210a0000000000000003000021000000000a000021080000a1010000610300002103000c8108
  | 7, 0 => 0x610808110800000800000001210400000901210000e1010000070000070c010100000000210300a10100000200000200000600e10000000400000900000400a1010000050000070000090021030000040000000401010000030000050c810800210800610400000800000400000110c10000610800000300000400000000e10100000300000000000900000000000600210000000100000200000500000900210900000101210400e10800e101012102000009012102000000000002002104
  | 7, 1 => 0x20000010061040c910900000200000600000100610400000800210000000600000900000100000500000a00000300000000000200e10810010400000500a10400000600000900000300000600000600000000000900000100000600000200000000000600000200000400000000000a00a10400000300000700000600e10310010200610200000000000600210800000700610000000200000100000000210000000100000100000000000300000a00000500000000000a00610a00e104
  | 7, 2 => 0x800000900000700000a00a10200e10200000900000810d10000e10a00000900000100a10100000100000000000400000100610000000200000a00000400000100000600000100000400000000000001210000000900000100610400000300000610010400000201210200000300210300e10200000a00000800a10101210400a10000210200000300a10000000900000200000500000500000300610200000000000500210000000a01210100e1030c010100610a000003000009000000
  | 7, 3 => 0x100000300210300e10200210400000100e1090000070021090121000c010100000900e10300610401210100a10400000500000000e10100a10200000a08010200000400000501210300000000000600000200000300000100000700000300000500000410010300610400000000610000e1000000060000000121030121030000010021000000080c010100000a00000200000a006102000008000000000005100103000009000000000006000000006104000000000000006100000007
  | 7, 4 => 0x10010300000900000700000500e10310010110010200a10200000900000000000400000800a1020000000000080000010000080000090000030000030c810800000110c10000610800610100000600000800000401210100210000000600000410010400000700000000000100000208510000000400000900e1090c010200000000000800000800000801210100000a0000080c910800000000000210d1000000040000020000090c010100000800610a000006000009000000000009000002
  | 7, 5 => 0x400000200000801210300610200e1000000000c010200000300000900000400000200000010010401210300000800000000000200000800210000000800a10100610110010400610100000000000700e10800610000000800000600000300000800000101210100000400000000e10800000300000800e10200610201210400000300a10300000900000a00610100000000000200000200000600610800210300000200000000000300e1080000020c9109000003000009000002000001
  | 7, 6 => 0x700000600000000000100000a00000000210400000800000200e10100000800210000000900000000000100a10200610100a1010c910900000000000000610100000000210000000300000200000700000500000800a1030000050000000000090061040000010c010100000410010400610000000610010300000600000100000500e10000a10300610100210300000300000600000000000100000100210400610300a108000001000002000003002100000004000007000007
  | 7, 7 => 0x600000800000800a10a00000200000800000a01210100000500a10000000400000300000000000401210000000700000510510300000400e10000000900000000000100000800610100000100210200000200000800000900a10300a10110c1000000030061040121020021090000080c010100000800000400000000000800000800000300a10300000300000801210000000300000200a10910010300000400210000000300210300000600e10000000a00000a000005000000000005
  | 7, 8 => 0x1210200000100000700000110510301210200210000210410010300a10a00000800000700210000000110010400000300000300000500000000000800000500000400000900000900000600000000000100000500e10100000a00000200000000000800000900000900e10900000200a10300000900a1090000080000030000020021030000081001030000050021030c010100000800000400000300210000a10800610300000600610300000a00e102000000002102000008000005000003
  | 7, 9 => 0x80061010121031001040000090000070000000c010110010200000700000800000600000200000000000600000300a10400610300000800000300000a00610100000600000400000200e1000c810801210100000000000000a10310c10000000500000900e1040000000000080000010000030000040000080c010100610800000a00000200000000000100000410010300000800000300e10200000300000000000400000600000001210000000200000000000700a108000006100104
  | 7, 10 => 0x100000000e10900000300000000610400000700000300000000000301210200000700000100000900a10100210000e10000000600000500000900210000610200000400000301210200000400000900000100610100000300000200000200610800000000000100000100000600000300000300000710510400000300000600000800000000610200000500210200000301210100210a01210100000300000400000600000200000100610000210000610a00e101000009002100000006
  | 7, 11 => 0xa10400000800000700000301210310c10000000800000900000900000400000400000500000400000300e10300000100000800000300210a00000a0000000000000061020021000000010021080061000000010000010000010000090000090021090000080000020000010021030c010200a10900000700000800000010510300000500000800000400000400210201210100000700e10800a10a00000300000300000400000200210300000a00000a000009012100000005002100100104
  | 7, 12 => 0x100000804010100000300000000000200000100e10800000810010400000500000500000600000500000800000901210100000100000800000600000808510000a10200000400610200610100000600210800000900000100000000210000610100000a00210000000800000000000500000500210100000400610300000000000300000710010200000300610101210000000800000800000000000a00000700610200000800000400a10110010300000200000900000000610900e102
  | 7, 13 => 0x100210a00000500000500000710510400000000000800000200000800000a01210100000900000800210310010400000100000800610400000400000a00610800000100000600000600e10100610810010300000500000500000200000a00000200610400000810010400000000000000000000210110010200000100000a00000300210801210410d10000000800000010010300e108012102000003000003000009012100006102000006000003000007000003000003012101000008
  | 7, 14 => 0x400000008010200210000000801210400000800000400210000000100a10a00000508010100a10a00000600000500000800a10800e10000000700610400e10900000800000100000100000701210000000900000400000000210100a10400000200000900610100e10000000200000300610400000300000400000100000100000300000900000300000200000300a10400210a10010400e10000a1020000080061040000070000080000040c810a0000070000090c0101000008000005
  | 7, 15 => 0x300000400000700000300000600000000000000000900000500000500000000210200000900a10200000800000501210000000001210110c10000000300000600000800e1080000000000070c010200210000610000000400000800000600000400000101210100000800000000210300000000000000000200a10a00000410010400000a0000060c010200000600000900210300000800e10910010300e100000005000006000003000009002104000001000000000003006103002102
  | 7, 16 => 0x1210200000400000600000600210300000100000000000000000a00000900e10000000001210100000600000800000400000a08510000000800000200000100000900000700000800000100000600000800000701210100000200000800000800000800000008510000000800000200000000210200000a00210400000400000200000810010401210200000300000300a10800000200210900a10200e10900210400000000000300a102002103000002002100000009000009000003000006
  | 7, 17 => 0x100210300e10000000a00000000000100210100000800000800000300000200000100000800000800000000e10900a10300000800000300210000000800000800000801210100000300000900000800610000000700000700000801210100000800000700a10100000900000300a10100000000000300a10100210900000801210000610100610200000800000400000900210800000800610304010100a10400610400210300e101000005000003100103000000000009000004000001
  | 7, 18 => 0x1210000210300000200e10900000300a10300610400000400000000000800000500000700e10a00000900000210010300000500000300000000000100000000000400610300610400000300000300000300000700000410010100000800000100000100000400000000000900000800000600210000a10200610900000001210000000500000200000000000600a10100000900610800000800000700000900000000610a00000600210a000005000000000000000008012100040101000000
  | 7, 19 => 0x500000000210a01210200610200000300210800610400210300000100000a00000600000900000600000210010400210300000400000100000300000000000100610300000000610100000000000100000100000700000a00610300210000610800000300000101210400000a00000000210000210000000500000a00000700a10300000000000000000600000101210000000800a1020000080000070061020000020000080000080000000000000021040c010100210100000400a102
  | 7, 20 => 0xe10000000900000100000100000000000400000000e10200000401210100000900000800000300000000000100000600000000000100000700000000000000e10000e10400000000000900000000000201210000000000000500000a00000900610200000100000000000201210100610100000400000510010100000500a1040000080000080061030000020000070000060021000000080000030851000000090000070000080000080c010100000200000a000003002101000009
  | 7, 21 => 0x200000200000000000800000300000000000700000a00000300000400000400000400000500a10400000900000900e10000210000000400000300000200000000610800a10200e10400610000000700000200610900000100e10800000200000600a10401210100000900000400000100000a00000000e10800000300000700000300000800000000000501210300000400000800a10100210a000002000000002108100104000007000008002100000001000003000005000009000001
  | 7, 22 => 0xa10101210100610900000404010201210000000800000200000000000100610000610a00610800000000210000000400000100e1000000000061010061040121000000090c010100000400000000000700000100000000000700000800210800000900000a00a10100000000000000000900000900210000210900000200000100000300610a00000500000300610200000800000600a10100a10a00000100000000000300000100610300610301210000000000000200000800a100
  | 7, 23 => 0x700000800610101210000000800000400000800000700000600000100000800000300000300610100000a00000a00000a10010400000000000900000000000600000200000a00000100000000210800610a00000a00000500000100000300000400000600000600610300000400210300000500000400000300000100000a00000200e10200000900000000000000000a0061010000020c010100000400000800000800a10300000a000000000000000001002102002100100103002103
  | 7, 24 => 0x300e10801210000610400000200000000a10a00610200000600000400610000000800e10800000600000200000a00000500000100000400000300000700000500a10101210000000410010400000000000800000000210810010300610300000200000500e10800a10a00a10100e10100000400610a00e1000000070000010000030851000061040000030000010061020061000000030000040000000000000061010c91080c010200000310d1000c0102000000000000000000000000
  | 7, 25 => 0x400000004010100210000210400210100000100000300000400000a0000050000000000000c810800000201210000000000000100210400000000000200000800610300000100000100000600000a00e10200000300610800000500210200000800000800000200000300610300000300000500000a00000500210100000801210000000400a10800000000000300000700000700610400610400a10100a10200a101000005000002000003000004000001000008000000002103000001
  | 7, 26 => 0x400a10800000900e10000610200000300000a00000600610300610400000a00610101210000000000000300000800000400000000210a00000300000a00000a00000400000500000100000300e10100000400000300000000000000000300210200000800000200610000000000000a10010200000a00000000000000000900000800610a000003002100000004000000000007104104006103000001105103000003000001006101000008100104100103000005000001000009000001
  | 7, 27 => 0x300000700e10000000300000200000100000500000900000700a10400210900000100210300e10400000400000700000500000900a10400000100000010010200000200000300610001210000000800000600000000000000000100000810010400000300000300000000000300000a00000000000000a10400000a00610a00000300000400000401210101210000000300610300000700000200000800000200610300e10000210400a10a00a101000000000008012101000008000009
  | 7, 28 => 0x100000600000600000000610100210300210a00000701210300000100a10900000600000000000400210800000900a10010010300000100000500000200000400000001210301210100610000000400000800000000000200000700000300000000000a00210108510000000300000800000900210300000300a1030000020121001001031001010000050021000000040000010000050000000000050000080000000000080061020000010000030c010100000000000000000000a10a
  | 7, 29 => 0x210000000400000800000700000100000700210800000a00000810010300000700000000000100000400000010510300000500610300000308010100000300000500610000e10800e10001210000210a00610100000a00000000000800000600610a0c010100000500000a0401020000040000050000060851000121020000000000010021030000010000000000030000080000000000000000060000050000031001030061000021030c010100000001210000e10a000001000007000000
  | 7, 30 => 0x500210a00000000000700000100000200000400000900610100000300000100000000a10200000500000000000a10d10000000900000600000000210300000200000200000408510000000100a10100000a08510000a1000c910a00000500000800000a00610000000500000000000000000000000800000200610100000300610000000a00610000a10000000500000000210000000800a10400000400000700210010c10100e1000c010200e102000000006101000004000001000000
  | 7, 31 => 0x400210000210000a1040000070061020000090000060c010201210400210a00000800000300a10100610a00000010010300000a0000000c010200610400000000000410010100000000000500000600000800610400000a0000000c910900000800a1040000030000030000030000010121000000020c010100210a00210a00000700210001210200000000000500000101210000000500210000000000000a00000800000000a10a000000000005000007000005000004000006006103
  | 7, 32 => 0xa0c810900000400610a00000700000400210300000000000800000000000100210000000001210300000300e10000210000000000210100610300e10100000004010101210001210301210001210000a10400000600000000000800000300000500000000000300210800000800000808510001210000000000000001210000210400000700000600000600000800000800000500000300000808010100000300000600000000210a00000000000900610300000a00610200e100000004
  | 7, 33 => 0x501210100000000610210510300000000e10000000200000300000610010400000400000500210a10010400000100000600000600000101210000000a0000070061000000010c810900000500000000000504010200000100000a00000000000401210300000600000608510000610000000108510000610000000200000000210400000200000200000600610a00000900a10400210000e10000000300000300000300000a00000600210400610000000000210900000600e108002101
  | 7, 34 => 0x900a10400210900000100000000000400a10200000a00210900000000000500000a00000300000300a10300000100a10200000000000000000400a10400000000000000000300610200000a00000500000a00000800000600000400a1030000060061080000060000060c810900000100000800610a00000300000000000000000100e1030061010021080000050000060021090000000c010100000701210300000300000a00000700000000210000000308510000610100000a000005
  | 7, 35 => 0x10d10100000100610a00a10200000800000500210100000000000500000000000a00000100000000000000a10300000300000300000200000000210a00000a00000800000000000100000700210400000100000000000000000001210300000800a10a00000500000000000000000800000500000500000500210a00000000610300000100000600000800000800000600a10300000000000a00610100610200000900000a00a10300000800000900000000000a002100000006000000
  | 7, 36 => 0xa00000100000a00000800000000210a00000a0021000000030000050000000021000061000000000000000c910800000000000400000600e10300000500000000000000000600610100000000000500000500210000000500000400a101
  | 8, 0 => 0x20a0200000a0203030009020303030701020300030a090302000203090608080000090108000000020201030002000a020302080908020701080303000300
  | 8, 1 => 0x4090201040102030303070a040200090102080001050103020001000300010109080801000a05010100030201000101010106000400040a000a090002010608
  | 8, 2 => 0x40306050202000a010303030a050a0a040104010800040502010902040a090a080008030101080003030001040100000303000a060203000904060a04020904
  | 8, 3 => 0x4010a040a02070904020103080000080a00050a0102040000000002030902080301020102030203000301090402000a0803000103000a040100000402030109
  | 8, 4 => 0x302020008040104020a0401010303010003030104080a0201020901080307030308080709010300030805040304080208030a00020308020002010a02000105
  | 8, 5 => 0xa000508000008000000040201010704080a01040309010300010009090008040208080508080003000101030a0a010800000309000406080001040205010801
  | 8, 6 => 0x30308010005060a0405030608000a0402020000030000090001000a030a0a050604040a000a0100060802000000040405000000000100000800040807
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1 roots_x0_1 7 s ws hint
  | 1 => checkCutEntry dom_x2_0 roots_x2_0 7 s ws hint
  | 2 => checkCutEntry dom_x3_0 roots_x3_0 7 s ws hint
  | 3 => checkCutEntry dom_x4_1 roots_x4_1 7 s ws hint
  | 4 => checkCutEntry dom_x5_1 roots_x5_1 7 s ws hint
  | 5 => checkCutEntry dom_x1_1 roots_x1_1 6 s ws hint
  | 6 => checkCutEntry dom_x4_0 roots_x4_0 6 s ws hint
  | 7 => checkCutEntry dom_x5_0 roots_x5_0 6 s ws hint
  | 8 => checkCutEntry dom_x0_1_x2_0 roots_x0_1_x2_0 6 s ws hint
  | 9 => checkCutEntry dom_x0_1_x3_0 roots_x0_1_x3_0 6 s ws hint
  | 10 => checkCutEntry dom_x4_1_x5_1 roots_x4_1_x5_1 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) (cvW s) (i % 64))
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1_x5_1 _ hc
  · contradiction
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 415 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 31 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 415 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_32 z6_64)) (range_split z6_96 (range_split z6_128 z6_160))) (range_split (range_split z6_192 (range_split z6_224 z6_256)) (range_split (range_split z6_288 z6_320) (range_split z6_352 z6_384))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 934 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 934 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_32 z7_64)) (range_split (range_split z7_96 z7_128) (range_split z7_160 z7_192))) (range_split (range_split (range_split z7_224 z7_256) (range_split z7_288 z7_320)) (range_split (range_split z7_352 z7_384) (range_split z7_416 z7_448)))) (range_split (range_split (range_split z7_480 (range_split z7_512 z7_544)) (range_split (range_split z7_576 z7_608) (range_split z7_640 z7_672))) (range_split (range_split (range_split z7_704 z7_736) (range_split z7_768 z7_800)) (range_split (range_split z7_832 z7_864) (range_split z7_896 z7_928)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 303 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 303 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_32) (range_split z8_64 (range_split z8_96 z8_128))) (range_split (range_split z8_160 z8_192) (range_split z8_224 (range_split z8_256 z8_288))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 26 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 12]⟩], 16⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [wit, PEqualNP.MetaComplexity.Monotone2]

theorem wit_eval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = Nat.testBit (3936929928 * 2 ^ 32 + 3364407424) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = Nat.testBit (3936929928 * 2 ^ 32 + 3364407424) (∑ i : Fin 6, if pt6 r.val i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936929928 * 2 ^ 32 + 3364407424) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => Nat.testBit (3936929928 * 2 ^ 32 + 3364407424) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.L_meta_83057_aux

theorem PEqualNP.Outside.L_meta_83057 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936929928 * 2 ^ 32 + 3364407424) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936929928 * 2 ^ 32 + 3364407424) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  have hle : 11 ≤ s := PEqualNP.Outside.L_meta_83057_aux.lower s hs
  exact ⟨PEqualNP.Outside.L_meta_83057_aux.wit, PEqualNP.Outside.L_meta_83057_aux.wit_mono, by simpa [PEqualNP.Outside.L_meta_83057_aux.wit, PEqualNP.CircuitLowerBounds.Circuit.size] using hle, PEqualNP.Outside.L_meta_83057_aux.wit_eval⟩
