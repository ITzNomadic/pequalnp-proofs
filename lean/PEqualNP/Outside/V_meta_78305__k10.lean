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

namespace PEqualNP.Outside.V_meta_78305__k10_aux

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
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaeaea88eac8c800
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def dom_x0_1 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_x0_1 : Nat := 0xaaaaaa88aa888800
def roots_x0_1 : List Nat := [0x8888888888888888, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def dom_x1_0 : Nat := 0x3333333333333333
def goal_x1_0 : Nat := 0x2222220022000000
def roots_x1_0 : List Nat := [0x2222222222222222, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000]
def dom_x1_1 : Nat := 0xcccccccccccccccc
def goal_x1_1 : Nat := 0xc8c8c888c8c8c800
def roots_x1_1 : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def dom_x2_0_x0_1 : Nat := 0xa0a0a0a0a0a0a0a
def goal_x2_0_x0_1 : Nat := 0xa0a0a080a080800
def roots_x2_0_x0_1 : List Nat := [0x808080808080808, 0xa000a000a000a00, 0xa0a00000a0a0000, 0xa0a0a0a00000000]
def dom_x2_0 : Nat := 0xf0f0f0f0f0f0f0f
def goal_x2_0 : Nat := 0xa0a0a080a080800
def roots_x2_0 : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def dom_x2_1_x0_1 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_x2_1_x0_1 : Nat := 0xa0a0a080a0808000
def roots_x2_1_x0_1 : List Nat := [0x8080808080808080, 0xa000a000a000a000, 0xa0a00000a0a00000, 0xa0a0a0a000000000]
def dom_x2_1 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_x2_1 : Nat := 0xe0e0e080e0c0c000
def roots_x2_1 : List Nat := [0xa0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0, 0xf000f000f000f000, 0xf0f00000f0f00000, 0xf0f0f0f000000000]
def dom_x3_0 : Nat := 0xff00ff00ff00ff
def goal_x3_0 : Nat := 0xea008800c80000
def roots_x3_0 : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000]
def dom_x3_1 : Nat := 0xff00ff00ff00ff00
def goal_x3_1 : Nat := 0xea00ea00ea00c800
def roots_x3_1 : List Nat := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def dom_x4_0 : Nat := 0xffff0000ffff
def goal_x4_0 : Nat := 0xea880000c800
def roots_x4_0 : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def dom_x4_1 : Nat := 0xffff0000ffff0000
def goal_x4_1 : Nat := 0xeaea0000eac80000
def roots_x4_1 : List Nat := [0xaaaa0000aaaa0000, 0xcccc0000cccc0000, 0xf0f00000f0f00000, 0xff000000ff000000, 0xffff000000000000]
def dom_x5_0 : Nat := 0xffffffff
def goal_x5_0 : Nat := 0xeac8c800
def roots_x5_0 : List Nat := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]
def dom_x5_1 : Nat := 0xffffffff00000000
def goal_x5_1 : Nat := 0xeaeaea8800000000
def roots_x5_1 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]

namespace S_x0_1
def pairsG : List (Nat × Nat) := [(1, 11), (1, 19), (1, 25), (1, 35), (1, 41), (1, 49), (3, 11), (3, 19), (3, 25), (3, 35), (3, 41), (3, 49), (5, 11), (5, 19), (5, 25), (5, 35), (5, 41), (5, 49), (7, 11), (7, 19), (7, 25), (7, 35), (7, 41), (7, 49), (9, 11), (9, 19), (9, 25), (9, 35), (9, 41), (9, 49), (13, 11), (13, 19), (13, 25), (13, 35), (13, 41), (13, 49), (17, 11), (17, 19), (17, 25), (17, 35), (17, 41), (17, 49), (21, 11), (21, 19), (21, 25), (21, 35), (21, 41), (21, 49), (33, 11), (33, 19), (33, 25), (33, 35), (33, 41), (33, 49), (37, 11), (37, 19), (37, 25), (37, 35), (37, 41), (37, 49), (7, 15), (7, 23), (7, 27), (7, 29), (7, 31), (7, 39), (7, 43), (7, 45), (7, 47), (7, 51), (7, 53), (7, 55), (7, 57), (7, 59), (7, 61), (7, 63), (13, 15), (13, 23), (13, 27), (13, 29), (13, 31), (13, 39), (13, 43), (13, 45), (13, 47), (13, 51), (13, 53), (13, 55), (13, 57), (13, 59), (13, 61), (13, 63), (21, 15), (21, 23), (21, 27), (21, 29), (21, 31), (21, 39), (21, 43), (21, 45), (21, 47), (21, 51), (21, 53), (21, 55), (21, 57), (21, 59), (21, 61), (21, 63), (37, 15), (37, 23), (37, 27), (37, 29), (37, 31), (37, 39), (37, 43), (37, 45), (37, 47), (37, 51), (37, 53), (37, 55), (37, 57), (37, 59), (37, 61), (37, 63)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 13, 13, 13, 13, 13, 13, 17, 17, 17, 17, 17, 17, 21, 21, 21, 21, 21, 21, 33, 33, 33, 33, 33, 33, 37, 37, 37, 37, 37, 37, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37]
def r2sG : List Nat := [11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 15, 23, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 15, 23, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 15, 23, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 15, 23, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63]
def mpG : Nat := ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x0_1.map (· &&& dom_x0_1)
def goalM : Nat := goal_x0_1 &&& dom_x0_1
def wireAt_b0 : Nat → Nat
  | 0 => 0xaaaaaaaa
  | 1 => 0xaa000000aa
  | 2 => 0x222200002222
  | 3 => 0x888800008888
  | 4 => 0xaaaa00000000
  | 5 => 0xaaaa0000aaaa
  | 6 => 0xaa00aa00aa00aa
  | 7 => 0xaaaaaa00000000
  | 8 => 0x2222222222222222
  | 9 => 0x22222222aaaaaaaa
  | 10 => 0x22aa22aa00000000
  | 11 => 0x8800880000000000
  | 12 => 0x8800880088008800
  | 13 => 0x8888000088880000
  | 14 => 0x8888888800000000
  | 15 => 0x8888888888880000
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0x8888888888888800
  | 1 => 0x8888888888888888
  | 2 => 0x8888aaaa8888aaaa
  | 3 => 0xaa00000000000000
  | 4 => 0xaa000000aa000000
  | 5 => 0xaa00aa00aa00aa00
  | 6 => 0xaa880000aa880000
  | 7 => 0xaa88888888888888
  | 8 => 0xaa88aa00aa88aa00
  | 9 => 0xaa88aa8800000000
  | 10 => 0xaa88aa8888888888
  | 11 => 0xaa88aa88aa00aa00
  | 12 => 0xaa88aa88aa888888
  | 13 => 0xaa88aa88aa88aa88
  | 14 => 0xaaaa000000000000
  | 15 => 0xaaaa000088880000
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xaaaa0000aa000000
  | 1 => 0xaaaa0000aaaa0000
  | 2 => 0xaaaa888888888888
  | 3 => 0xaaaa8888aaaa0000
  | 4 => 0xaaaa8888aaaa8888
  | 5 => 0xaaaaaa00aa00aa00
  | 6 => 0xaaaaaa00aaaa0000
  | 7 => 0xaaaaaa00aaaa8800
  | 8 => 0xaaaaaa00aaaaaa00
  | 9 => 0xaaaaaaaa00000000
  | 10 => 0xaaaaaaaa00aa00aa
  | 11 => 0xaaaaaaaa88000000
  | 12 => 0xaaaaaaaa88008800
  | 13 => 0xaaaaaaaa88880000
  | 14 => 0xaaaaaaaa88888800
  | 15 => 0xaaaaaaaa88888888
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xaaaaaaaaaa00aa00
  | 1 => 0xaaaaaaaaaaaa0000
  | 2 => 0xaaaaaaaaaaaa8888
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => ((0xfffffffffff <<< 64) ||| 0xf000ffffffffffff)
  | 1 => ((0xffff00000000fff <<< 64) ||| 0xffff000000ffffff)
  | 2 => ((0xffff0000ffff000 <<< 64) ||| 0xfff000fff03f03f)
  | 3 => ((0xfff <<< 64) ||| 0xf000000000fc0fc0)
  | 4 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 5 => ((0xffff0000fffffff <<< 64) ||| 0xffff000fffffffff)
  | 6 => ((0xffffffff0000fff <<< 64) ||| 0xfffffff000ffffff)
  | 7 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 8 => ((0xffffffffffff000 <<< 64) ||| 0xfffffffff03f03f)
  | 9 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 10 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => 0
  | 1 => ((0xfff <<< 64) ||| 0xf000000000fc0fc0)
  | 2 => ((0xffff0000fffffff <<< 64) ||| 0xffff000fffffffff)
  | 3 => 0
  | 4 => 0
  | 5 => ((0xffff000 <<< 64) ||| 0xfff000000)
  | 6 => 0
  | 7 => ((0xfff <<< 64) ||| 0xf000000000fc0fc0)
  | 8 => ((0xffff000 <<< 64) ||| 0xfff000000)
  | 9 => 0
  | 10 => ((0xfff <<< 64) ||| 0xf000000000fc0fc0)
  | 11 => ((0xffff000 <<< 64) ||| 0xfff000000)
  | 12 => ((0xfff <<< 64) ||| 0xf000000000fc0fc0)
  | 13 => ((0xfffffff <<< 64) ||| 0xf000000ffffc0fc0)
  | 14 => 0
  | 15 => 0
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => 0
  | 1 => ((0xffff0000000 <<< 64) ||| 0xfff000000000)
  | 2 => ((0xfff <<< 64) ||| 0xf000000000fc0fc0)
  | 3 => ((0xffff0000000 <<< 64) ||| 0xfff000000000)
  | 4 => ((0xffff0000fff <<< 64) ||| 0xf000fff000fc0fc0)
  | 5 => ((0xffff000 <<< 64) ||| 0xfff000000)
  | 6 => ((0xffff0000000 <<< 64) ||| 0xfff000000000)
  | 7 => ((0xffff0000000 <<< 64) ||| 0xfff000000000)
  | 8 => ((0xffffffff000 <<< 64) ||| 0xffffff000000)
  | 9 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 10 => ((0xffffffff0000fff <<< 64) ||| 0xfffffff000ffffff)
  | 11 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 12 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 13 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 14 => ((0xffff00000000000 <<< 64) ||| 0xfff000000000000)
  | 15 => ((0xffff00000000fff <<< 64) ||| 0xffff000000fc0fc0)
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => ((0xffff0000ffff000 <<< 64) ||| 0xfff000fff000000)
  | 1 => ((0xffffffff0000000 <<< 64) ||| 0xffffff000000000)
  | 2 => ((0xffffffff0000fff <<< 64) ||| 0xfffffff000fc0fc0)
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => ((0x1f001f001f001 <<< 64) ||| 0xf1c71c71c71c71c7)
  | 1 => ((0x2000200020002 <<< 64) ||| 0x208208208208208)
  | 2 => ((0x8000800080008 <<< 64) ||| 0x410410410410410)
  | 3 => ((0x16101610161016 <<< 64) ||| 0x1249249249249249)
  | 4 => ((0x1e001e001e001e <<< 64) ||| 0x618618618618618)
  | 5 => ((0x1e101e101e101e <<< 64) ||| 0x1659659659659659)
  | 6 => ((0xe220e220e220e2 <<< 64) ||| 0x2aaaaaaaaaaaaaaa)
  | 7 => ((0xfe00fe00fe00fe <<< 64) ||| 0xe38e38e38e38e38)
  | 8 => ((0x548854885488548 <<< 64) ||| 0x8d34d34d34d34d34)
  | 9 => ((0x549f549f549f549 <<< 64) ||| 0xfdf7df7df7df7df7)
  | 10 => ((0x5ea05ea05ea05ea <<< 64) ||| 0xe38e38e38e38e38)
  | 11 => ((0xa140a140a140a14 <<< 64) ||| 0)
  | 12 => ((0xa155a155a155a15 <<< 64) ||| 0x5041041041041041)
  | 13 => ((0xaa16aa16aa16aa1 <<< 64) ||| 0x6082082082082082)
  | 14 => ((0xab60ab60ab60ab6 <<< 64) ||| 0x208208208208208)
  | 15 => ((0xab76ab76ab76ab7 <<< 64) ||| 0x628a28a28a28a28a)
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => ((0xab77ab77ab77ab7 <<< 64) ||| 0x72cb2cb2cb2cb2cb)
  | 1 => ((0xab77ab77ab77ab7 <<< 64) ||| 0x72cb2cb2cb2cb2cb)
  | 2 => ((0xabf7abf7abf7abf <<< 64) ||| 0x76db6db6db6db6db)
  | 3 => ((0xf000f000f000f00 <<< 64) ||| 0)
  | 4 => ((0xf01cf01cf01cf01 <<< 64) ||| 0xc104104104104104)
  | 5 => ((0xf1ddf1ddf1ddf1d <<< 64) ||| 0xd555555555555555)
  | 6 => ((0xfa1efa1efa1efa1 <<< 64) ||| 0xe186186186186186)
  | 7 => ((0xfb77fb77fb77fb7 <<< 64) ||| 0x72cb2cb2cb2cb2cb)
  | 8 => ((0xfbdffbdffbdffbd <<< 64) ||| 0xf5d75d75d75d75d7)
  | 9 => ((0xfbe0fbe0fbe0fbe <<< 64) ||| 0x618618618618618)
  | 10 => ((0xfbf7fbf7fbf7fbf <<< 64) ||| 0x76db6db6db6db6db)
  | 11 => ((0xfbfdfbfdfbfdfbf <<< 64) ||| 0xd75d75d75d75d75d)
  | 12 => ((0xfbfffbfffbfffbf <<< 64) ||| 0xf7df7df7df7df7df)
  | 13 => ((0xfbfffbfffbfffbf <<< 64) ||| 0xf7df7df7df7df7df)
  | 14 => ((0xfe00fe00fe00fe0 <<< 64) ||| 0x820820820820820)
  | 15 => ((0xfe16fe16fe16fe1 <<< 64) ||| 0x68a28a28a28a28a2)
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => ((0xfe1cfe1cfe1cfe1 <<< 64) ||| 0xc924924924924924)
  | 1 => ((0xfe1efe1efe1efe1 <<< 64) ||| 0xe9a69a69a69a69a6)
  | 2 => ((0xff77ff77ff77ff7 <<< 64) ||| 0x7aebaebaebaebaeb)
  | 3 => ((0xff7eff7eff7eff7 <<< 64) ||| 0xebaebaebaebaebae)
  | 4 => ((0xff7fff7fff7fff7 <<< 64) ||| 0xfbefbefbefbefbef)
  | 5 => ((0xffddffddffddffd <<< 64) ||| 0xdd75d75d75d75d75)
  | 6 => ((0xffdeffdeffdeffd <<< 64) ||| 0xedb6db6db6db6db6)
  | 7 => ((0xffdfffdfffdfffd <<< 64) ||| 0xfdf7df7df7df7df7)
  | 8 => ((0xffdfffdfffdfffd <<< 64) ||| 0xfdf7df7df7df7df7)
  | 9 => ((0xffe0ffe0ffe0ffe <<< 64) ||| 0xe38e38e38e38e38)
  | 10 => ((0xffe2ffe2ffe2ffe <<< 64) ||| 0x2ebaebaebaebaeba)
  | 11 => ((0xfff4fff4fff4fff <<< 64) ||| 0x4e38e38e38e38e38)
  | 12 => ((0xfff5fff5fff5fff <<< 64) ||| 0x5e79e79e79e79e79)
  | 13 => ((0xfff6fff6fff6fff <<< 64) ||| 0x6ebaebaebaebaeba)
  | 14 => ((0xfff7fff7fff7fff <<< 64) ||| 0x7efbefbefbefbefb)
  | 15 => ((0xfff7fff7fff7fff <<< 64) ||| 0x7efbefbefbefbefb)
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => ((0xfffdfffdfffdfff <<< 64) ||| 0xdf7df7df7df7df7d)
  | 1 => ((0xfffefffefffefff <<< 64) ||| 0xefbefbefbefbefbe)
  | 2 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 6
  | 3 => 23
  | 4 => 31
  | 5 => 8
  | 6 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [29,39,41]
  | 1 => [27,33,47]
  | 2 => [26,38,48]
  | 3 => [17,38,48]
  | 4 => [28,40,41]
  | 5 => [29,33,46]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x11bc264e
  | 1 => 0x1cce026a
  | 2 => 0x23164051
  | 3 => 0x2ac411da
  | 4 => 0x2cac4340
  | 5 => 0x396c291a
  | _ => 0

def st_3_b0 : Nat → List Nat
  | 0 => [27,33,41,47]
  | 1 => [21,33,34,49]
  | 2 => [21,28,33,41]
  | 3 => [17,21,39,41]
  | 4 => [21,31,36,41]
  | 5 => [17,25,33,48]
  | 6 => [17,30,37,49]
  | 7 => [17,38,41,48]
  | 8 => [14,21,35,47]
  | 9 => [27,33,47]
  | 10 => [17,21,33,45]
  | 11 => [17,21,32,49]
  | 12 => [29,33,47,48]
  | 13 => [17,21,33,41]
  | 14 => [21,27,33,47]
  | 15 => [21,23,33,41]
  | _ => []
def st_3_b1 : Nat → List Nat
  | 0 => [16,21,33,41]
  | 1 => [7,17,21,33]
  | 2 => [17,21,33,43]
  | 3 => [17,24,33,45]
  | 4 => [10,17,21,33]
  | 5 => [17,20,40,41]
  | 6 => [12,29,33,41]
  | _ => []
def st_3 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_3_b0 (i % 16)
  | 1 => st_3_b1 (i % 16)
  | _ => []

def ht_3_b0 : Nat → Nat
  | 0 => 0x16eb7bf
  | 1 => 0x28a2a23
  | 2 => 0x7646ad7
  | 3 => 0x96fb550
  | 4 => 0xaf955e2
  | 5 => 0xc0fae7a
  | 6 => 0xd2dd688
  | 7 => 0xf64c72f
  | 8 => 0x1631d7e7
  | 9 => 0x1cce026a
  | 10 => 0x212008fb
  | 11 => 0x273f1c2b
  | 12 => 0x333f3345
  | 13 => 0x33b99577
  | 14 => 0x36406777
  | 15 => 0x3662b07f
  | _ => 0
def ht_3_b1 : Nat → Nat
  | 0 => 0x3bc18ea8
  | 1 => 0x4f601286
  | 2 => 0x54f36dd1
  | 3 => 0x56d2b659
  | 4 => 0x7844419e
  | 5 => 0x934d585b
  | 6 => 0xc22b5b8a
  | _ => 0
def ht_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_3_b0 (i % 16)
  | 1 => ht_3_b1 (i % 16)
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [17,18,21,33,41]
  | 1 => [15,17,21,33,41]
  | 2 => [9,17,21,33,41]
  | 3 => [17,21,33,41,45]
  | 4 => [17,21,33,41,42]
  | 5 => [3,17,21,33,41]
  | 6 => [4,17,21,33,41]
  | 7 => [17,21,22,33,41]
  | 8 => [17,21,40,41,49]
  | 9 => [8,21,33,41]
  | 10 => [6,17,33,41]
  | 11 => [17,21,33,41,50]
  | 12 => [17,21,33,45]
  | 13 => [1,17,21,33,41]
  | 14 => [12,17,21,33,44]
  | 15 => [17,21,33,47,48]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [17,21,29,33,41]
  | 1 => [6,17,21,33,41]
  | 2 => [17,21,33,41]
  | 3 => [2,17,21,33,41]
  | 4 => [17,21,30,33,49]
  | 5 => [13,21,33,36,41]
  | 6 => [0,5,17,21]
  | 7 => [17,21,33,41,48]
  | 8 => [17,20,21,33,41]
  | 9 => [17,19,21,33,41]
  | 10 => [5,8,21,41]
  | 11 => [11,17,21,33,41]
  | 12 => [17,20,40,41]
  | 13 => [12,17,21,33,41]
  | 14 => [12,29,33,41]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x16a5143
  | 1 => 0x4ed5147
  | 2 => 0x53491d5
  | 3 => 0x5c0be50
  | 4 => 0x7ac41da
  | 5 => 0xd409402
  | 6 => 0xd5bc11a
  | 7 => 0xe55a574
  | 8 => 0x12ac56b3
  | 9 => 0x182086a2
  | 10 => 0x189a5063
  | 11 => 0x200c9f10
  | 12 => 0x212008fb
  | 13 => 0x23233b5a
  | 14 => 0x2701a4d8
  | 15 => 0x2af2c247
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x307374fb
  | 1 => 0x320cb570
  | 2 => 0x33b99577
  | 3 => 0x35d05355
  | 4 => 0x464bf791
  | 5 => 0x504820e7
  | 6 => 0x6230531b
  | 7 => 0x6537bc32
  | 8 => 0x6e057ff2
  | 9 => 0x73fdd715
  | 10 => 0x88b68857
  | 11 => 0x8dfda72f
  | 12 => 0x934d585b
  | 13 => 0xb9deea8c
  | 14 => 0xc22b5b8a
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [8,21,33,41]
  | 1 => [6,17,33,41]
  | 2 => [17,21,29,33,41]
  | 3 => [6,17,21,33,41]
  | 4 => [17,21,33,41]
  | 5 => [17,21,33,41,48]
  | 6 => [17,20,21,33,41]
  | 7 => [12,17,21,33,41]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0x182086a2
  | 1 => 0x189a5063
  | 2 => 0x307374fb
  | 3 => 0x320cb570
  | 4 => 0x33b99577
  | 5 => 0x6537bc32
  | 6 => 0x6e057ff2
  | 7 => 0xb9deea8c
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [17,21,33,41]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0x33b99577
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x0_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1 == dom_x0_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1 goalM u ys) : RunD dom_x0_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x0_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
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

namespace S_x1_0
def pairsG : List (Nat × Nat) := [(0, 25), (0, 41), (0, 49), (1, 25), (1, 41), (1, 49), (4, 25), (4, 41), (4, 49), (5, 25), (5, 41), (5, 49), (8, 25), (8, 41), (8, 49), (9, 25), (9, 41), (9, 49), (12, 25), (12, 41), (12, 49), (13, 25), (13, 41), (13, 49), (16, 25), (16, 41), (16, 49), (17, 25), (17, 41), (17, 49), (20, 25), (20, 41), (20, 49), (21, 25), (21, 41), (21, 49), (24, 25), (24, 41), (24, 49), (28, 25), (28, 41), (28, 49), (32, 25), (32, 41), (32, 49), (33, 25), (33, 41), (33, 49), (36, 25), (36, 41), (36, 49), (37, 25), (37, 41), (37, 49), (40, 25), (40, 41), (40, 49), (44, 25), (44, 41), (44, 49), (48, 25), (48, 41), (48, 49), (52, 25), (52, 41), (52, 49), (56, 25), (56, 41), (56, 49), (60, 25), (60, 41), (60, 49), (13, 29), (13, 45), (13, 53), (13, 57), (13, 61), (21, 29), (21, 45), (21, 53), (21, 57), (21, 61), (37, 29), (37, 45), (37, 53), (37, 57), (37, 61), (60, 29), (60, 45), (60, 53), (60, 57), (60, 61), (28, 29), (44, 45), (52, 53), (56, 57)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 1, 4, 4, 4, 5, 5, 5, 8, 8, 8, 9, 9, 9, 12, 12, 12, 13, 13, 13, 16, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 24, 24, 24, 28, 28, 28, 32, 32, 32, 33, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 44, 44, 44, 48, 48, 48, 52, 52, 52, 56, 56, 56, 60, 60, 60, 13, 13, 13, 13, 13, 21, 21, 21, 21, 21, 37, 37, 37, 37, 37, 60, 60, 60, 60, 60, 28, 44, 52, 56]
def r2sG : List Nat := [25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 25, 41, 49, 29, 45, 53, 57, 61, 29, 45, 53, 57, 61, 29, 45, 53, 57, 61, 29, 45, 53, 57, 61, 29, 45, 53, 57]
def mpG : Nat := ((0xffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x1_0.map (· &&& dom_x1_0)
def goalM : Nat := goal_x1_0 &&& dom_x1_0
def wireAt : Nat → Nat
  | 0 => 0x2200220022002200
  | 1 => 0x2222000022220000
  | 2 => 0x2222222222222222
  | 3 => 0x3300330033003300
  | 4 => 0x3333000033330000
  | 5 => 0x3333333300000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => ((0x1f00 <<< 64) ||| 0xe38000)
  | 1 => ((0x3e000 <<< 64) ||| 0xe38000000)
  | 2 => ((0x7fff00 <<< 64) ||| 0x38e00e38e38e38)
  | 3 => ((0xbf801ffc <<< 64) ||| 0xfc003f000fff000)
  | 4 => ((0xdf83e0ff <<< 64) ||| 0xf00003ffff000000)
  | 5 => ((0xeffc00ff <<< 64) ||| 0xfffffc0000000000)
  | _ => 0

def p2At : Nat → Nat
  | 0 => ((0xbdef7b6d <<< 64) ||| 0xb6db6db6db6db6db)
  | 1 => ((0xdef7bdb6 <<< 64) ||| 0xdb6db6db6db6db6d)
  | 2 => ((0xffffffff <<< 64) ||| 0xffffffffffffffff)
  | 3 => ((0xbdef7b6d <<< 64) ||| 0xb6db6db6db6db6db)
  | 4 => ((0xdef7bdb6 <<< 64) ||| 0xdb6db6db6db6db6d)
  | 5 => ((0xef7bdedb <<< 64) ||| 0x6db6db6db6db6db6)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,5]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x3435bb39
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [1,2,3,5]
  | 1 => [2,3,4,5]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x3cb791c8
  | 1 => 0xb4e2022a
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [2,3,4,5]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0xb4e2022a
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x1_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_0 == dom_x1_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_0 goalM u ys) : RunD dom_x1_0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x1_0 roots_x1_0 goal_x1_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_0 goal_x1_0 := by
    have h0 : isConstB dom_x1_0 goal_x1_0 = false := by decide +kernel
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
end S_x1_0
theorem low_x1_0 : Lower dom_x1_0 roots_x1_0 goal_x1_0 5 := S_x1_0.noCircuit

namespace S_x1_1
def pairsG : List (Nat × Nat) := [(2, 11), (2, 14), (2, 19), (2, 22), (2, 35), (3, 11), (3, 14), (3, 19), (3, 22), (3, 35), (6, 11), (6, 14), (6, 19), (6, 22), (6, 35), (7, 11), (7, 14), (7, 19), (7, 22), (7, 35), (10, 11), (10, 14), (10, 19), (10, 22), (10, 35), (18, 11), (18, 14), (18, 19), (18, 22), (18, 35), (26, 11), (26, 14), (26, 19), (26, 22), (26, 35), (34, 11), (34, 14), (34, 19), (34, 22), (34, 35), (38, 11), (38, 14), (38, 19), (38, 22), (38, 35), (42, 11), (42, 14), (42, 19), (42, 22), (42, 35), (50, 11), (50, 14), (50, 19), (50, 22), (50, 35), (58, 11), (58, 14), (58, 19), (58, 22), (58, 35), (7, 15), (7, 23), (7, 27), (7, 30), (7, 31), (7, 39), (7, 43), (7, 46), (7, 47), (7, 51), (7, 54), (7, 55), (7, 59), (7, 62), (7, 63), (38, 15), (38, 23), (38, 27), (38, 30), (38, 31), (38, 39), (38, 43), (38, 46), (38, 47), (38, 51), (38, 54), (38, 55), (38, 59), (38, 62), (38, 63), (58, 15), (58, 23), (58, 27), (58, 30), (58, 31), (58, 39), (58, 43), (58, 46), (58, 47), (58, 51), (58, 54), (58, 55), (58, 59), (58, 62), (58, 63), (26, 27), (26, 30), (42, 43), (42, 46), (50, 51), (50, 54)]
def r1sG : List Nat := [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 18, 18, 18, 18, 18, 26, 26, 26, 26, 26, 34, 34, 34, 34, 34, 38, 38, 38, 38, 38, 42, 42, 42, 42, 42, 50, 50, 50, 50, 50, 58, 58, 58, 58, 58, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 26, 26, 42, 42, 50, 50]
def r2sG : List Nat := [11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 11, 14, 19, 22, 35, 15, 23, 27, 30, 31, 39, 43, 46, 47, 51, 54, 55, 59, 62, 63, 15, 23, 27, 30, 31, 39, 43, 46, 47, 51, 54, 55, 59, 62, 63, 15, 23, 27, 30, 31, 39, 43, 46, 47, 51, 54, 55, 59, 62, 63, 27, 30, 43, 46, 51, 54]
def mpG : Nat := ((0x7fffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x1_1.map (· &&& dom_x1_1)
def goalM : Nat := goal_x1_1 &&& dom_x1_1
def wireAt : Nat → Nat
  | 0 => 0x8888888888888888
  | 1 => 0xc0c0c0c0c0c0c0c0
  | 2 => 0xcc00cc00cc00cc00
  | 3 => 0xcccc0000cccc0000
  | 4 => 0xcccccc00cccccc00
  | 5 => 0xcccccccc00000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => ((0x7ff <<< 64) ||| 0xf0000000000f83e0)
  | 1 => ((0x3ffffff <<< 64) ||| 0xf0001f00000ffc00)
  | 2 => ((0x1ffffc000000 <<< 64) ||| 0xf83e007c1f00000)
  | 3 => ((0x67fffc000000 <<< 64) ||| 0xffc0007fe000000)
  | 4 => ((0x7ffffc000000 <<< 64) ||| 0xfffe007fff00000)
  | 5 => ((0x79fffffff800 <<< 64) ||| 0xffffff800000000)
  | _ => 0

def p2At : Nat → Nat
  | 0 => ((0x2b6ddedbbdb7 <<< 64) ||| 0x7ad6b5ad6b5ad6b5)
  | 1 => ((0x55b6ef6ddedb <<< 64) ||| 0xb5294a5294a5294a)
  | 2 => ((0x1fc7778eef1d <<< 64) ||| 0xd18c6318c6318c63)
  | 3 => ((0x67f87bf0f7e1 <<< 64) ||| 0xe6318c6318c6318c)
  | 4 => ((0x7fff7ffefffd <<< 64) ||| 0xf7bdef7bdef7bdef)
  | 5 => ((0x79ff83ff07fe <<< 64) ||| 0x842108421084210)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def st_3 : Nat → List Nat
  | 0 => [0,1,4,5]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x8a422c3a
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,1,2,3,5]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0xd4898dc3
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x1_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1 == dom_x1_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1 goalM u ys) : RunD dom_x1_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x1_1 roots_x1_1 goal_x1_1 5 := by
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
theorem low_x1_1 : Lower dom_x1_1 roots_x1_1 goal_x1_1 5 := S_x1_1.noCircuit

namespace S_x2_0_x0_1
def pairsG : List (Nat × Nat) := [(1, 11), (1, 19), (1, 25), (1, 35), (1, 41), (1, 49), (3, 11), (3, 19), (3, 25), (3, 35), (3, 41), (3, 49), (9, 11), (9, 19), (9, 25), (9, 35), (9, 41), (9, 49), (17, 11), (17, 19), (17, 25), (17, 35), (17, 41), (17, 49), (33, 11), (33, 19), (33, 25), (33, 35), (33, 41), (33, 49), (3, 27), (3, 43), (3, 51), (3, 57), (3, 59), (9, 27), (9, 43), (9, 51), (9, 57), (9, 59), (17, 27), (17, 43), (17, 51), (17, 57), (17, 59), (33, 27), (33, 43), (33, 51), (33, 57), (33, 59)]
def r1sG : List Nat := [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 17, 17, 17, 17, 17, 17, 33, 33, 33, 33, 33, 33, 3, 3, 3, 3, 3, 9, 9, 9, 9, 9, 17, 17, 17, 17, 17, 33, 33, 33, 33, 33]
def r2sG : List Nat := [11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 11, 19, 25, 35, 41, 49, 27, 43, 51, 57, 59, 27, 43, 51, 57, 59, 27, 43, 51, 57, 59, 27, 43, 51, 57, 59]
def mpG : Nat := 0x3ffffffffffff
def xsM : List Nat := roots_x2_0_x0_1.map (· &&& dom_x2_0_x0_1)
def goalM : Nat := goal_x2_0_x0_1 &&& dom_x2_0_x0_1
def wireAt_b0 : Nat → Nat
  | 0 => 0xa0a0000
  | 1 => 0xa0a0a0a
  | 2 => 0xa0a00000a0a
  | 3 => 0xa0a0a0a0a0a
  | 4 => 0x2000200020002
  | 5 => 0xa00000a0a0000
  | 6 => 0xa000a000a000a
  | 7 => 0x200020002000200
  | 8 => 0x202020202020202
  | 9 => 0x20a020a00000000
  | 10 => 0x20a020a020a020a
  | 11 => 0x800080000000000
  | 12 => 0x800080008000800
  | 13 => 0x808000008080000
  | 14 => 0x808080800000000
  | 15 => 0x808080808000800
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0x808080808080808
  | 1 => 0xa0000000a000000
  | 2 => 0xa000a0000000000
  | 3 => 0xa000a000a000a00
  | 4 => 0xa020a020a020a02
  | 5 => 0xa0800000a080000
  | 6 => 0xa0808080a080808
  | 7 => 0xa080a000a080a00
  | 8 => 0xa080a0808080808
  | 9 => 0xa080a080a000a00
  | 10 => 0xa080a080a080a08
  | 11 => 0xa0a000000000000
  | 12 => 0xa0a00000a0a0000
  | 13 => 0xa0a00000a0a0a0a
  | 14 => 0xa0a08000a0a0000
  | 15 => 0xa0a08000a0a0800
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xa0a080800000000
  | 1 => 0xa0a08080a0a0808
  | 2 => 0xa0a0a0000000000
  | 3 => 0xa0a0a000a0a0000
  | 4 => 0xa0a0a000a0a0a00
  | 5 => 0xa0a0a0800000000
  | 6 => 0xa0a0a080a000a00
  | 7 => 0xa0a0a0a00000000
  | 8 => 0xa0a0a0a08000800
  | 9 => 0xa0a0a0a08080000
  | 10 => 0xa0a0a0a08080800
  | 11 => 0xa0a0a0a08080808
  | 12 => 0xa0a0a0a0a000000
  | 13 => 0xa0a0a0a0a000a00
  | 14 => 0xa0a0a0a0a080000
  | 15 => 0xa0a0a0a0a0a0000
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0808
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => 0x1f0000fc0000
  | 1 => 0x1fffc0ffffff
  | 2 => 0x3e0ffff03ffff
  | 3 => 0x3ffffffffffff
  | 4 => 0x3ff003ffc003f
  | 5 => 0x1f0000fc0000
  | 6 => 0x3ff07fffc0fff
  | 7 => 0xf80003f000
  | 8 => 0x3fff83ffff03f
  | 9 => 0x3e0003f000000
  | 10 => 0x3ffffffffffff
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => 0x7c0000fc0
  | 1 => 0
  | 2 => 0
  | 3 => 0xf80003f000
  | 4 => 0x3fff83ffff03f
  | 5 => 0
  | 6 => 0x7c0000fc0
  | 7 => 0xf80003f000
  | 8 => 0x7c0000fc0
  | 9 => 0xf80003f000
  | 10 => 0xffc003ffc0
  | 11 => 0
  | 12 => 0x1f0000fc0000
  | 13 => 0x1fffc0ffffff
  | 14 => 0x1f0000fc0000
  | 15 => 0x1f0000fc0000
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => 0
  | 1 => 0x1f07c0fc0fc0
  | 2 => 0
  | 3 => 0x1f0000fc0000
  | 4 => 0x1ff800fff000
  | 5 => 0
  | 6 => 0xf80003f000
  | 7 => 0x3e0003f000000
  | 8 => 0x3e0003f000000
  | 9 => 0x3e0003f000000
  | 10 => 0x3e0003f000000
  | 11 => 0x3e007ff000fc0
  | 12 => 0x3e0003f000000
  | 13 => 0x3e0f83f03f000
  | 14 => 0x3e0003f000000
  | 15 => 0x3ff003ffc0000
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => 0x3ff07fffc0fc0
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => 0x210846186186
  | 1 => 0x2108471c71c7
  | 2 => 0x421099659659
  | 3 => 0x6318df7df7df
  | 4 => 0x20820820
  | 5 => 0xa529669a69a6
  | 6 => 0x84212aaaaaaa
  | 7 => 0x1084214514514
  | 8 => 0x1084234d34d34
  | 9 => 0x18c6338e38e38
  | 10 => 0x18c633efbefbe
  | 11 => 0x2529480000000
  | 12 => 0x2739cc1041041
  | 13 => 0x2b5ad42082082
  | 14 => 0x2d6b588208208
  | 15 => 0x2f7bdc9249249
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => 0x2f7bdcb2cb2cb
  | 1 => 0x339ce44104104
  | 2 => 0x35ad690410410
  | 3 => 0x37bded5555555
  | 4 => 0x37bdef5d75d75
  | 5 => 0x3bdef46186186
  | 6 => 0x3ffffcf3cf3cf
  | 7 => 0x3ffffd75d75d7
  | 8 => 0x3ffffdb6db6db
  | 9 => 0x3ffffdd75d75d
  | 10 => 0x3ffffdf7df7df
  | 11 => 0x39ce720820820
  | 12 => 0x3bdef669a69a6
  | 13 => 0x3bdef679e79e7
  | 14 => 0x3ffffe69a69a6
  | 15 => 0x3ffffe79e79e7
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => 0x3def7a8a28a28
  | 1 => 0x3ffffefbefbef
  | 2 => 0x3def7b0c30c30
  | 3 => 0x3fffff6db6db6
  | 4 => 0x3fffff7df7df7
  | 5 => 0x3def7b8e38e38
  | 6 => 0x3fffffdf7df7d
  | 7 => 0x3def7b8e38e38
  | 8 => 0x3fffff9e79e79
  | 9 => 0x3fffffaebaeba
  | 10 => 0x3fffffbefbefb
  | 11 => 0x3fffffbefbefb
  | 12 => 0x3fffffcf3cf3c
  | 13 => 0x3fffffdf7df7d
  | 14 => 0x3fffffefbefbe
  | 15 => 0x3fffffefbefbe
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => 0x3ffffffffffff
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 7
  | 3 => 23
  | 4 => 34
  | 5 => 8
  | 6 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [22,36,44]
  | 1 => [19,33,42]
  | 2 => [23,33,39]
  | 3 => [16,36,44]
  | 4 => [26,31,40]
  | 5 => [28,38,43]
  | 6 => [16,38,47]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0xd4dbe07
  | 1 => 0xfcd9ec8
  | 2 => 0x1456defc
  | 3 => 0x18971b9e
  | 4 => 0x2d63ba88
  | 5 => 0x3882a17e
  | 6 => 0x3beb3d7c
  | _ => 0

def st_3_b0 : Nat → List Nat
  | 0 => [16,19,30,39]
  | 1 => [16,19,34,47]
  | 2 => [19,33,39,41]
  | 3 => [16,19,35,39]
  | 4 => [15,19,28,43]
  | 5 => [16,18,35,45]
  | 6 => [14,25,28,43]
  | 7 => [19,24,28,39]
  | 8 => [16,19,31,39]
  | 9 => [23,33,39]
  | 10 => [19,21,33,39]
  | 11 => [22,28,36,39]
  | 12 => [25,28,39,43]
  | 13 => [16,19,35,45]
  | 14 => [5,16,19,39]
  | 15 => [16,19,31,40]
  | _ => []
def st_3_b1 : Nat → List Nat
  | 0 => [16,19,28,46]
  | 1 => [16,19,28,39]
  | 2 => [16,18,28,45]
  | 3 => [16,19,28,37]
  | 4 => [9,16,19,28]
  | 5 => [13,19,33,39]
  | 6 => [26,28,43,45]
  | _ => []
def st_3 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_3_b0 (i % 16)
  | 1 => st_3_b1 (i % 16)
  | _ => []

def ht_3_b0 : Nat → Nat
  | 0 => 0x10c4ec8
  | 1 => 0x1df2cb8
  | 2 => 0x38cdf0f
  | 3 => 0x5d096e4
  | 4 => 0x92bba75
  | 5 => 0xd33913b
  | 6 => 0xf2631fc
  | 7 => 0x1099a973
  | 8 => 0x11a9d5ef
  | 9 => 0x1456defc
  | 10 => 0x18a8b6ba
  | 11 => 0x19ed92b3
  | 12 => 0x1a161b35
  | 13 => 0x202605c0
  | 14 => 0x208cf99f
  | 15 => 0x224cccce
  | _ => 0
def ht_3_b1 : Nat → Nat
  | 0 => 0x27e8bd15
  | 1 => 0x2b02ffc9
  | 2 => 0x3265fa20
  | 3 => 0x414f0147
  | 4 => 0x601c9d99
  | 5 => 0x642c66b8
  | 6 => 0x660a5cad
  | _ => 0
def ht_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_3_b0 (i % 16)
  | 1 => ht_3_b1 (i % 16)
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [14,19,28,39,43]
  | 1 => [12,16,19,28,40]
  | 2 => [16,19,35,39]
  | 3 => [10,16,19,28,39]
  | 4 => [0,16,19,28,39]
  | 5 => [2,6,16,39]
  | 6 => [16,19,27,28,47]
  | 7 => [19,24,28,39]
  | 8 => [16,19,28,34,39]
  | 9 => [16,26,28,36,39]
  | 10 => [3,16,19,28,39]
  | 11 => [16,19,28,39,48]
  | 12 => [16,19,26,28,39]
  | 13 => [4,16,19,28,39]
  | 14 => [15,16,19,28,39]
  | 15 => [16,17,19,28,44]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [16,19,28,39]
  | 1 => [16,19,28,39,41]
  | 2 => [16,18,28,45]
  | 3 => [16,19,20,28,39]
  | 4 => [2,8,19,39]
  | 5 => [16,19,28,32,39]
  | 6 => [7,16,19,28,39]
  | 7 => [16,19,28,29,39]
  | 8 => [16,19,27,28,39]
  | 9 => [11,16,19,28,39]
  | 10 => [8,16,19,28,39]
  | 11 => [16,19,28,36,39]
  | 12 => [13,19,33,39]
  | 13 => [16,19,28,39,44]
  | 14 => [1,16,19,28,39]
  | 15 => [6,16,28,39]
  | _ => []
def st_4_b2 : Nat → List Nat
  | 0 => [16,19,28,45,47]
  | 1 => [13,16,19,28,39]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | 2 => st_4_b2 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x2f3e5d1
  | 1 => 0x416e886
  | 2 => 0x5d096e4
  | 3 => 0xa4de252
  | 4 => 0xabfb2f7
  | 5 => 0xb0b9ad7
  | 6 => 0xb8a2433
  | 7 => 0x1099a973
  | 8 => 0x10e4b785
  | 9 => 0x12792650
  | 10 => 0x14182238
  | 11 => 0x18169a57
  | 12 => 0x184535cf
  | 13 => 0x18a51cb7
  | 14 => 0x1b99e140
  | 15 => 0x26df520f
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x2b02ffc9
  | 1 => 0x311a82b9
  | 2 => 0x3265fa20
  | 3 => 0x396c4ec5
  | 4 => 0x3993692c
  | 5 => 0x3ece3fff
  | 6 => 0x3f830bdd
  | 7 => 0x495eec83
  | 8 => 0x4c5f7289
  | 9 => 0x4d9f76f6
  | 10 => 0x50c5ef86
  | 11 => 0x5a008c83
  | 12 => 0x642c66b8
  | 13 => 0x673ae29a
  | 14 => 0x701f82bb
  | 15 => 0x74dc751e
  | _ => 0
def ht_4_b2 : Nat → Nat
  | 0 => 0x7f2a9b55
  | 1 => 0x91ba0a62
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | 2 => ht_4_b2 (i % 16)
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [16,19,26,28,39]
  | 1 => [16,19,28,39]
  | 2 => [16,19,27,28,39]
  | 3 => [8,16,19,28,39]
  | 4 => [16,19,28,36,39]
  | 5 => [1,16,19,28,39]
  | 6 => [6,16,28,39]
  | 7 => [13,16,19,28,39]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0x184535cf
  | 1 => 0x2b02ffc9
  | 2 => 0x4c5f7289
  | 3 => 0x50c5ef86
  | 4 => 0x5a008c83
  | 5 => 0x701f82bb
  | 6 => 0x74dc751e
  | 7 => 0x91ba0a62
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [16,19,28,39]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0x2b02ffc9
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x2_0_x0_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0_x0_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0_x0_1 == dom_x2_0_x0_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0_x0_1 goalM u ys) : RunD dom_x2_0_x0_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0_x0_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 7 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x2_0_x0_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x2_0_x0_1 roots_x2_0_x0_1 goal_x2_0_x0_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0_x0_1 goal_x2_0_x0_1 := by
    have h0 : isConstB dom_x2_0_x0_1 goal_x2_0_x0_1 = false := by decide +kernel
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
end S_x2_0_x0_1
theorem low_x2_0_x0_1 : Lower dom_x2_0_x0_1 roots_x2_0_x0_1 goal_x2_0_x0_1 7 := S_x2_0_x0_1.noCircuit

theorem low_x2_0 : Lower dom_x2_0 roots_x2_0 goal_x2_0 8 :=
  lower_slice (d := dom_x2_0) (dSub := dom_x2_0_x0_1) (T := goal_x2_0) (TSub := goal_x2_0_x0_1) (L := 7)
    (roots := roots_x2_0) (rootsSub := roots_x2_0_x0_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 10, 11)]
    (by decide +kernel) (by decide +kernel) low_x2_0_x0_1

namespace S_x2_1_x0_1
def pairsG : List (Nat × Nat) := [(5, 15), (5, 23), (5, 29), (5, 39), (5, 45), (5, 53), (7, 15), (7, 23), (7, 29), (7, 39), (7, 45), (7, 53), (13, 15), (13, 23), (13, 29), (13, 39), (13, 45), (13, 53), (21, 15), (21, 23), (21, 29), (21, 39), (21, 45), (21, 53), (37, 15), (37, 23), (37, 29), (37, 39), (37, 45), (37, 53), (7, 31), (7, 47), (7, 55), (7, 61), (7, 63), (13, 31), (13, 47), (13, 55), (13, 61), (13, 63), (21, 31), (21, 47), (21, 55), (21, 61), (21, 63), (37, 31), (37, 47), (37, 55), (37, 61), (37, 63)]
def r1sG : List Nat := [5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 21, 21, 21, 21, 21, 21, 37, 37, 37, 37, 37, 37, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 21, 21, 21, 21, 21, 37, 37, 37, 37, 37]
def r2sG : List Nat := [15, 23, 29, 39, 45, 53, 15, 23, 29, 39, 45, 53, 15, 23, 29, 39, 45, 53, 15, 23, 29, 39, 45, 53, 15, 23, 29, 39, 45, 53, 31, 47, 55, 61, 63, 31, 47, 55, 61, 63, 31, 47, 55, 61, 63, 31, 47, 55, 61, 63]
def mpG : Nat := 0x3ffffffffffff
def xsM : List Nat := roots_x2_1_x0_1.map (· &&& dom_x2_1_x0_1)
def goalM : Nat := goal_x2_1_x0_1 &&& dom_x2_1_x0_1
def wireAt_b0 : Nat → Nat
  | 0 => 0x80808080
  | 1 => 0xa0a0a0a0
  | 2 => 0xa0000000a0
  | 3 => 0x80008080808080
  | 4 => 0xa0000000a00000
  | 5 => 0xa000a000a000a0
  | 6 => 0xa0a0a000a0a0a0
  | 7 => 0x20002000a000a000
  | 8 => 0x2020202020202020
  | 9 => 0x2020a0a02020a0a0
  | 10 => 0x8000800000000000
  | 11 => 0x8000800080008000
  | 12 => 0x8080808000000000
  | 13 => 0x8080808080800000
  | 14 => 0x8080808080808080
  | 15 => 0x80a080a080a080a0
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0xa000000000000000
  | 1 => 0xa0000000a0000000
  | 2 => 0xa000a00000000000
  | 3 => 0xa000a000a0000000
  | 4 => 0xa000a000a0008000
  | 5 => 0xa000a000a000a000
  | 6 => 0xa0808080a0808080
  | 7 => 0xa080a000a000a000
  | 8 => 0xa080a000a080a000
  | 9 => 0xa080a08000000000
  | 10 => 0xa080a08080808080
  | 11 => 0xa080a080a000a000
  | 12 => 0xa080a080a0808080
  | 13 => 0xa080a080a080a080
  | 14 => 0xa0a0000000000000
  | 15 => 0xa0a0000080800000
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xa0a00000a0a00000
  | 1 => 0xa0a000a0a0a000a0
  | 2 => 0xa0a0808080808080
  | 3 => 0xa0a08080a0808080
  | 4 => 0xa0a08080a0a00000
  | 5 => 0xa0a08080a0a08080
  | 6 => 0xa0a0a000a000a000
  | 7 => 0xa0a0a000a080a000
  | 8 => 0xa0a0a000a0a00000
  | 9 => 0xa0a0a000a0a0a000
  | 10 => 0xa0a0a080a000a000
  | 11 => 0xa0a0a080a0a0a080
  | 12 => 0xa0a0a0a000000000
  | 13 => 0xa0a0a0a080008000
  | 14 => 0xa0a0a0a080800000
  | 15 => 0xa0a0a0a080808080
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xa0a0a0a0a0000000
  | 1 => 0xa0a0a0a0a000a000
  | 2 => 0xa0a0a0a0a0a00000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => 0x7c0000fc0
  | 1 => 0x1fffc0ffffff
  | 2 => 0x3e007ff000fff
  | 3 => 0x7c0000fc0
  | 4 => 0x1f0000fc0000
  | 5 => 0x3ff07fffc0fff
  | 6 => 0x3ffffffffffff
  | 7 => 0xf80003f000
  | 8 => 0x3fff83ffff03f
  | 9 => 0x3ffffffffffff
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0x7c0000fc0
  | 15 => 0x3ff07fffc0fff
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0xf80003f000
  | 6 => 0x7c0000fc0
  | 7 => 0xf80003f000
  | 8 => 0xf80003f000
  | 9 => 0
  | 10 => 0x7c0000fc0
  | 11 => 0xf80003f000
  | 12 => 0x7c0000fc0
  | 13 => 0xffc003ffc0
  | 14 => 0
  | 15 => 0
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => 0x1f0000fc0000
  | 1 => 0x3ff07fffc0fff
  | 2 => 0x7c0000fc0
  | 3 => 0x7c0000fc0
  | 4 => 0x1f0000fc0000
  | 5 => 0x1f07c0fc0fc0
  | 6 => 0xf80003f000
  | 7 => 0xf80003f000
  | 8 => 0x1f0000fc0000
  | 9 => 0x1ff800fff000
  | 10 => 0xf80003f000
  | 11 => 0x1fffc0ffffc0
  | 12 => 0x3e0003f000000
  | 13 => 0x3e0003f000000
  | 14 => 0x3e0003f000000
  | 15 => 0x3e007ff000fc0
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => 0x3e0003f000000
  | 1 => 0x3e0f83f03f000
  | 2 => 0x3ff003ffc0000
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => 0x2108430c30c3
  | 1 => 0x2108471c71c7
  | 2 => 0x8208208
  | 3 => 0xa5294b2cb2cb
  | 4 => 0x8421228a28a2
  | 5 => 0x84212aaaaaaa
  | 6 => 0xc631bbefbefb
  | 7 => 0x1294a55555555
  | 8 => 0x1084234d34d34
  | 9 => 0x14a52bdf7df7d
  | 10 => 0x2529480000000
  | 11 => 0x2739cc1041041
  | 12 => 0x2d6b588208208
  | 13 => 0x2f7bdca28a28a
  | 14 => 0x2f7bdcb2cb2cb
  | 15 => 0x2f7bdebaebaeb
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => 0x318c600000000
  | 1 => 0x339ce44104104
  | 2 => 0x35ad690410410
  | 3 => 0x37bded4514514
  | 4 => 0x37bded5555555
  | 5 => 0x37bded5555555
  | 6 => 0x3ffffcf3cf3cf
  | 7 => 0x3ffffd5555555
  | 8 => 0x3ffffd75d75d7
  | 9 => 0x3def798618618
  | 10 => 0x3ffffdb6db6db
  | 11 => 0x3ffffdd75d75d
  | 12 => 0x3ffffdf7df7df
  | 13 => 0x3ffffdf7df7df
  | 14 => 0x39ce720820820
  | 15 => 0x3bdef628a28a2
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => 0x3bdef669a69a6
  | 1 => 0x3bdef6ebaebae
  | 2 => 0x3ffffebaebaeb
  | 3 => 0x3ffffefbefbef
  | 4 => 0x3ffffeebaebae
  | 5 => 0x3ffffefbefbef
  | 6 => 0x3fffff5d75d75
  | 7 => 0x3fffff7df7df7
  | 8 => 0x3fffff6db6db6
  | 9 => 0x3fffff7df7df7
  | 10 => 0x3fffffdf7df7d
  | 11 => 0x3ffffffffffff
  | 12 => 0x3def7b8e38e38
  | 13 => 0x3fffff9e79e79
  | 14 => 0x3fffffaebaeba
  | 15 => 0x3fffffbefbefb
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => 0x3fffffcf3cf3c
  | 1 => 0x3fffffdf7df7d
  | 2 => 0x3fffffefbefbe
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 6
  | 3 => 23
  | 4 => 33
  | 5 => 8
  | 6 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [27,32,47]
  | 1 => [14,39,50]
  | 2 => [24,37,46]
  | 3 => [14,38,50]
  | 4 => [32,42,47]
  | 5 => [28,41,44]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x718841
  | 1 => 0x44d1ce1
  | 2 => 0x1915734e
  | 3 => 0x2caac22c
  | 4 => 0x2e8a129d
  | 5 => 0x496d36da
  | _ => 0

def st_3_b0 : Nat → List Nat
  | 0 => [14,21,31,50]
  | 1 => [27,32,47]
  | 2 => [14,27,32,44]
  | 3 => [14,26,32,49]
  | 4 => [14,21,38,50]
  | 5 => [14,19,32,49]
  | 6 => [14,20,32,44]
  | 7 => [26,32,44,49]
  | 8 => [3,21,32,44]
  | 9 => [11,29,32,45]
  | 10 => [18,26,32,49]
  | 11 => [14,40,44,49]
  | 12 => [21,26,32,44]
  | 13 => [14,32,42,44]
  | 14 => [14,24,37,44]
  | 15 => [14,17,41,44]
  | _ => []
def st_3_b1 : Nat → List Nat
  | 0 => [14,23,32,44]
  | 1 => [14,27,36,44]
  | 2 => [21,32,35,44]
  | 3 => [7,14,32,44]
  | 4 => [21,37,47,50]
  | 5 => [21,26,40,44]
  | 6 => [14,21,32,44]
  | _ => []
def st_3 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_3_b0 (i % 16)
  | 1 => st_3_b1 (i % 16)
  | _ => []

def ht_3_b0 : Nat → Nat
  | 0 => 0x63c562
  | 1 => 0x718841
  | 2 => 0x3f3ed15
  | 3 => 0x7dcd7f8
  | 4 => 0xccb3af7
  | 5 => 0x10ef7dad
  | 6 => 0x177cf20e
  | 7 => 0x1a2b438e
  | 8 => 0x1e3e81e9
  | 9 => 0x230b6569
  | 10 => 0x28cbc436
  | 11 => 0x2b056ebe
  | 12 => 0x31894b2f
  | 13 => 0x320c7771
  | 14 => 0x3c540eff
  | 15 => 0x53e783f9
  | _ => 0
def ht_3_b1 : Nat → Nat
  | 0 => 0x5a061f8d
  | 1 => 0x76fe8fe0
  | 2 => 0x78b49a22
  | 3 => 0x7e841d0e
  | 4 => 0x80d2e26c
  | 5 => 0x93ecf3ed
  | 6 => 0xdfffcda1
  | _ => 0
def ht_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_3_b0 (i % 16)
  | 1 => ht_3_b1 (i % 16)
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [9,14,21,32,44]
  | 1 => [14,27,32,44]
  | 2 => [14,21,30,32,44]
  | 3 => [11,14,29,32,44]
  | 4 => [21,32,37,44,47]
  | 5 => [8,21,32,44]
  | 6 => [1,8,21,32]
  | 7 => [0,14,21,32,44]
  | 8 => [14,21,32,44,50]
  | 9 => [14,17,21,32,48]
  | 10 => [21,30,32,34,44]
  | 11 => [2,14,21,32,44]
  | 12 => [14,21,22,32,44]
  | 13 => [14,15,21,32,44]
  | 14 => [21,26,32,44]
  | 15 => [14,18,32,44,49]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [14,21,32,43,44]
  | 1 => [1,14,21,32,44]
  | 2 => [4,14,21,32,44]
  | 3 => [14,21,41,44,50]
  | 4 => [14,16,21,32,44]
  | 5 => [14,17,41,44]
  | 6 => [14,21,32,47,50]
  | 7 => [14,21,32,44,48]
  | 8 => [14,21,25,32,44]
  | 9 => [12,14,21,32,44]
  | 10 => [14,21,32,33,44]
  | 11 => [6,14,21,32,44]
  | 12 => [14,21,32,44,47]
  | 13 => [13,14,21,32,44]
  | 14 => [5,14,32,44]
  | 15 => [10,14,21,32,44]
  | _ => []
def st_4_b2 : Nat → List Nat
  | 0 => [14,21,32,44]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | 2 => st_4_b2 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x6fc1db
  | 1 => 0x3f3ed15
  | 2 => 0x41da13b
  | 3 => 0x52f66fc
  | 4 => 0x85c7ecf
  | 5 => 0xb1d00fc
  | 6 => 0xb86dd92
  | 7 => 0xd8bba54
  | 8 => 0xf781ea5
  | 9 => 0x101d15cc
  | 10 => 0x18123d2f
  | 11 => 0x28ca3ab2
  | 12 => 0x28dd3510
  | 13 => 0x2c801cd8
  | 14 => 0x31894b2f
  | 15 => 0x326e19ad
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x34224116
  | 1 => 0x3b957d3c
  | 2 => 0x3bd5e803
  | 3 => 0x4d9a54c6
  | 4 => 0x4eda88dc
  | 5 => 0x53e783f9
  | 6 => 0x54d32140
  | 7 => 0x5562efcf
  | 8 => 0x5ea21b5a
  | 9 => 0x63116de6
  | 10 => 0x64d8e8a7
  | 11 => 0x78cdbeda
  | 12 => 0x8086a341
  | 13 => 0x8368623c
  | 14 => 0x84b86fdc
  | 15 => 0xc124f74a
  | _ => 0
def ht_4_b2 : Nat → Nat
  | 0 => 0xdfffcda1
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | 2 => ht_4_b2 (i % 16)
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [14,21,30,32,44]
  | 1 => [8,21,32,44]
  | 2 => [14,21,32,44,50]
  | 3 => [1,14,21,32,44]
  | 4 => [12,14,21,32,44]
  | 5 => [14,21,32,44,47]
  | 6 => [5,14,32,44]
  | 7 => [14,21,32,44]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0x41da13b
  | 1 => 0xb1d00fc
  | 2 => 0xf781ea5
  | 3 => 0x3b957d3c
  | 4 => 0x63116de6
  | 5 => 0x8086a341
  | 6 => 0x84b86fdc
  | 7 => 0xdfffcda1
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [14,21,32,44]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0xdfffcda1
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 7 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 7 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 7 ys) ys = true) : ¬ RunD dom_x2_1_x0_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_1_x0_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xff000000ff00, 8)], [(0xff000000ff00, 8), (0xffff0000, 16)], [(0xff00ff00, 24), (0xffff0000, 16)], [(0xff00ff00, 24)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_1_x0_1 == dom_x2_1_x0_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 7 zs symsG zs (hk 7 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_1_x0_1 goalM u ys) : RunD dom_x2_1_x0_1 goalM u (ori ys) :=
  pickMin_runD 7 ys h symsG ys (hk 7 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_1_x0_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 7 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x2_1_x0_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x2_1_x0_1 roots_x2_1_x0_1 goal_x2_1_x0_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_1_x0_1 goal_x2_1_x0_1 := by
    have h0 : isConstB dom_x2_1_x0_1 goal_x2_1_x0_1 = false := by decide +kernel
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
end S_x2_1_x0_1
theorem low_x2_1_x0_1 : Lower dom_x2_1_x0_1 roots_x2_1_x0_1 goal_x2_1_x0_1 7 := S_x2_1_x0_1.noCircuit

theorem low_x2_1 : Lower dom_x2_1 roots_x2_1 goal_x2_1 8 :=
  lower_slice (d := dom_x2_1) (dSub := dom_x2_1_x0_1) (T := goal_x2_1) (TSub := goal_x2_1_x0_1) (L := 7)
    (roots := roots_x2_1) (rootsSub := roots_x2_1_x0_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 28, 29)]
    (by decide +kernel) (by decide +kernel) low_x2_1_x0_1

namespace S_x3_0
def pairsG : List (Nat × Nat) := [(0, 19), (0, 22), (0, 35), (0, 49), (1, 19), (1, 22), (1, 35), (1, 49), (2, 19), (2, 22), (2, 35), (2, 49), (3, 19), (3, 22), (3, 35), (3, 49), (4, 19), (4, 22), (4, 35), (4, 49), (5, 19), (5, 22), (5, 35), (5, 49), (6, 19), (6, 22), (6, 35), (6, 49), (7, 19), (7, 22), (7, 35), (7, 49), (16, 19), (16, 22), (16, 35), (16, 49), (17, 19), (17, 22), (17, 35), (17, 49), (18, 19), (18, 22), (18, 35), (18, 49), (20, 19), (20, 22), (20, 35), (20, 49), (21, 19), (21, 22), (21, 35), (21, 49), (32, 19), (32, 22), (32, 35), (32, 49), (33, 19), (33, 22), (33, 35), (33, 49), (34, 19), (34, 22), (34, 35), (34, 49), (36, 19), (36, 22), (36, 35), (36, 49), (37, 19), (37, 22), (37, 35), (37, 49), (38, 19), (38, 22), (38, 35), (38, 49), (48, 19), (48, 22), (48, 35), (48, 49), (50, 19), (50, 22), (50, 35), (50, 49), (52, 19), (52, 22), (52, 35), (52, 49), (7, 23), (7, 39), (7, 51), (7, 53), (7, 54), (7, 55), (21, 23), (21, 39), (21, 51), (21, 53), (21, 54), (21, 55), (37, 23), (37, 39), (37, 51), (37, 53), (37, 54), (37, 55), (38, 23), (38, 39), (38, 51), (38, 53), (38, 54), (38, 55), (50, 23), (50, 39), (50, 51), (50, 53), (50, 54), (50, 55), (52, 23), (52, 39), (52, 51), (52, 53), (52, 54), (52, 55)]
def r1sG : List Nat := [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 20, 20, 20, 20, 21, 21, 21, 21, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 48, 48, 48, 48, 50, 50, 50, 50, 52, 52, 52, 52, 7, 7, 7, 7, 7, 7, 21, 21, 21, 21, 21, 21, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52]
def r2sG : List Nat := [19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 19, 22, 35, 49, 23, 39, 51, 53, 54, 55, 23, 39, 51, 53, 54, 55, 23, 39, 51, 53, 54, 55, 23, 39, 51, 53, 54, 55, 23, 39, 51, 53, 54, 55, 23, 39, 51, 53, 54, 55]
def mpG : Nat := ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x3_0.map (· &&& dom_x3_0)
def goalM : Nat := goal_x3_0 &&& dom_x3_0
def wireAt_b0 : Nat → Nat
  | 0 => 0xff00ff
  | 1 => 0xff000000ff
  | 2 => 0xf000f000f000f
  | 3 => 0x33003300330033
  | 4 => 0x50005000500050
  | 5 => 0x55005500550055
  | 6 => 0xa000a000a000a0
  | 7 => 0xaa000000aa0000
  | 8 => 0xaa008800aa0088
  | 9 => 0xaa00aa00000000
  | 10 => 0xaa00aa00880000
  | 11 => 0xaa00aa00880088
  | 12 => 0xaa00aa00aa00aa
  | 13 => 0xc0000000c00000
  | 14 => 0xc8008800c80088
  | 15 => 0xc800c800c800c8
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0xcc000000cc0000
  | 1 => 0xcc008800cc0088
  | 2 => 0xcc00cc00000000
  | 3 => 0xcc00cc00cc0000
  | 4 => 0xcc00cc00cc00cc
  | 5 => 0xe000e000e000e0
  | 6 => 0xea000000ea0000
  | 7 => 0xea00aa00ea00aa
  | 8 => 0xf0000000f00000
  | 9 => 0xf000c000f000c0
  | 10 => 0xf000f000000000
  | 11 => 0xf000f000c000c0
  | 12 => 0xf000f000f000f0
  | 13 => 0xf000ff00f000ff
  | 14 => 0xf800f800f800f8
  | 15 => 0xfa000000fa0000
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xfa00aa00fa00aa
  | 1 => 0xfa00f000fa00f0
  | 2 => 0xfa00fa00000000
  | 3 => 0xfa00fa00f000f0
  | 4 => 0xfa00fa00fa00fa
  | 5 => 0xff000000ff0000
  | 6 => 0xff00aa00000000
  | 7 => 0xff00aa00ff00aa
  | 8 => 0xff00cc00000000
  | 9 => 0xff00cc00ff00cc
  | 10 => 0xff00f000ff00f0
  | 11 => 0xff00ff00000000
  | 12 => 0xff00ff00550055
  | 13 => 0xff00ff00aa00aa
  | 14 => 0xff00ff00cc0000
  | 15 => 0xff00ff00f000f0
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xff00ff00ff0000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => ((0xfff000000 <<< 64) ||| 0xfffffffffffff)
  | 1 => ((0xfff03f000fff <<< 64) ||| 0xfff00000ffffffff)
  | 2 => ((0x3f0000000ff000 <<< 64) ||| 0xfff00fff0000ffff)
  | 3 => ((0xfc003ffc0f0f0ff <<< 64) ||| 0xffff0ff00ff00ff)
  | 4 => ((0xfc0fc0000f00f0f <<< 64) ||| 0xf0000f0f0000)
  | 5 => ((0xffffc0000ffff0f <<< 64) ||| 0xf0f0ff0f0f0f0f0f)
  | 6 => ((0x3ffff0000f0 <<< 64) ||| 0xf0000f0f00000)
  | 7 => ((0xfc0000000 <<< 64) ||| 0xf00f000000000)
  | 8 => ((0xfff000000 <<< 64) ||| 0xf00f0f000f000)
  | 9 => ((0x3f0000000f0 <<< 64) ||| 0xf00000000000000)
  | 10 => ((0x3f0000000f0 <<< 64) ||| 0xf00000000000000)
  | 11 => ((0x3f03f0000f0 <<< 64) ||| 0xf000000f000f000)
  | 12 => ((0x3ffff0000f0 <<< 64) ||| 0xf0f00f0f0f0f0f0)
  | 13 => 0
  | 14 => ((0x3f000000 <<< 64) ||| 0xf000f000)
  | 15 => ((0xfc003f000f00 <<< 64) ||| 0xff00f000)
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => ((0x3f0000000f0000 <<< 64) ||| 0xf0000000000)
  | 1 => ((0x3f00003f0f0000 <<< 64) ||| 0xf00f000f000)
  | 2 => ((0x3ffc00000f0f00 <<< 64) ||| 0xf000000000000000)
  | 3 => ((0x3ffc00000f0f00 <<< 64) ||| 0xf0000f0000000000)
  | 4 => ((0x3ffc003f0f0f00 <<< 64) ||| 0xf0000f00ff00ff00)
  | 5 => ((0xffffff000ff0 <<< 64) ||| 0xf0000fff00000)
  | 6 => ((0xfc0000000 <<< 64) ||| 0xf00f000000000)
  | 7 => ((0x3ffff0000f0 <<< 64) ||| 0xf0f00f0f0f0f0f0)
  | 8 => ((0xfc0000fc0f00000 <<< 64) ||| 0xff00000000000)
  | 9 => ((0xfc0fc0ffff00f00 <<< 64) ||| 0xff000ff000000)
  | 10 => ((0xfc0fff000f00fff <<< 64) ||| 0)
  | 11 => ((0xfc0fff03ff00fff <<< 64) ||| 0xff000000)
  | 12 => ((0xfc0fffffff00fff <<< 64) ||| 0xff000ffff0000)
  | 13 => ((0xfc0fffffff00fff <<< 64) ||| 0xfffff000ffffffff)
  | 14 => ((0xfc0fffffff00fff <<< 64) ||| 0xff000fffff000)
  | 15 => ((0xfc0000fc0f00000 <<< 64) ||| 0xff0f000000000)
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => ((0xfc003fffff000f0 <<< 64) ||| 0xf0ff0f0f0f0f0f0)
  | 1 => ((0xfc0fffffff00fff <<< 64) ||| 0xff0f0ffff0000)
  | 2 => ((0xfc0fff000f00fff <<< 64) ||| 0xf00000000000000)
  | 3 => ((0xfc0fffffff00fff <<< 64) ||| 0xf0ff000ffff0000)
  | 4 => ((0xfc0fffffff00fff <<< 64) ||| 0xf0ff0f0fffff0f0)
  | 5 => ((0xfff000fc0fff000 <<< 64) ||| 0xfffff00000000)
  | 6 => ((0xfff03f000fff0f0 <<< 64) ||| 0xf00000000000000)
  | 7 => ((0xfff03fffffff0f0 <<< 64) ||| 0xf0ffffff0f0f0f0)
  | 8 => ((0xffffc0000ffff00 <<< 64) ||| 0xf000000000000000)
  | 9 => ((0xffffc0fffffff00 <<< 64) ||| 0xf00fffffff00ff00)
  | 10 => ((0xfffffffffffffff <<< 64) ||| 0xfffffffff0000)
  | 11 => ((0xffffff000ffffff <<< 64) ||| 0xfff0000000000000)
  | 12 => ((0xffffff000ffffff <<< 64) ||| 0xfff0ff0f0f0f0f0f)
  | 13 => ((0xfffffffffffffff <<< 64) ||| 0xffff00f0f0f0f0f0)
  | 14 => ((0xffffff000ffffff <<< 64) ||| 0xfff00f0000000000)
  | 15 => ((0xfffffffffffffff <<< 64) ||| 0xfffff000ffff0000)
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => ((0xfffffffc0ffffff <<< 64) ||| 0xffffffff00000000)
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => ((0x41041041333333 <<< 64) ||| 0x3333333333333333)
  | 1 => ((0x82082082444444 <<< 64) ||| 0x4444444444444444)
  | 2 => ((0x104104104dddddd <<< 64) ||| 0xdddddddddddddddd)
  | 3 => ((0x208208208888888 <<< 64) ||| 0x8888888888888888)
  | 4 => ((0x410410410222222 <<< 64) ||| 0x2222222222222222)
  | 5 => ((0x410410410222222 <<< 64) ||| 0x2222222222222222)
  | 6 => ((0xaebaebaeb000000 <<< 64) ||| 0)
  | 7 => ((0xb6db6db6d999999 <<< 64) ||| 0x9999999999999999)
  | 8 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 9 => ((0xbaebaebaecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 10 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 11 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 12 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 13 => ((0xc71c71c71222222 <<< 64) ||| 0x2222222222222222)
  | 14 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | 15 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => ((0xd75d75d75333333 <<< 64) ||| 0x3333333333333333)
  | 1 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | 2 => ((0xdb6db6db6444444 <<< 64) ||| 0x4444444444444444)
  | 3 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | 4 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | 5 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 6 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 7 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 8 => ((0xe79e79e79222222 <<< 64) ||| 0x2222222222222222)
  | 9 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 10 => ((0xebaebaeba000000 <<< 64) ||| 0)
  | 11 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 12 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 13 => ((0xefbefbefb666666 <<< 64) ||| 0x6666666666666666)
  | 14 => ((0xfffffffff777777 <<< 64) ||| 0x7777777777777777)
  | 15 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 1 => ((0xfffffffffbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 2 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 3 => ((0xfffffffffeeeeee <<< 64) ||| 0xeeeeeeeeeeeeeeee)
  | 4 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 5 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 6 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 7 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 8 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 9 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 10 => ((0xfffffffffbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 11 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 12 => ((0xfbefbefbeeeeeee <<< 64) ||| 0xeeeeeeeeeeeeeeee)
  | 13 => ((0xfffffffffdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 14 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 15 => ((0xfffffffffeeeeee <<< 64) ||| 0xeeeeeeeeeeeeeeee)
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 3
  | 3 => 18
  | 4 => 36
  | 5 => 26
  | 6 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [9,14,37]
  | 1 => [9,20,31]
  | 2 => [9,15,31]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x4a1bf9e5
  | 1 => 0x9bd21a5c
  | 2 => 0xec9fab95
  | _ => 0

def st_3_b0 : Nat → List Nat
  | 0 => [9,15,20,37]
  | 1 => [9,20,28,31]
  | 2 => [9,20,32,37]
  | 3 => [12,16,28,40]
  | 4 => [9,15,37,43]
  | 5 => [12,15,34,37]
  | 6 => [12,20,31,43]
  | 7 => [9,20,30,37]
  | 8 => [8,16,28,43]
  | 9 => [12,20,22,43]
  | 10 => [7,9,20,24]
  | 11 => [12,15,31,43]
  | 12 => [9,20,31,36]
  | 13 => [9,20,36,37]
  | 14 => [9,12,20,31]
  | 15 => [9,20,31]
  | _ => []
def st_3_b1 : Nat → List Nat
  | 0 => [20,23,37,43]
  | 1 => [10,20,28,37]
  | _ => []
def st_3 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_3_b0 (i % 16)
  | 1 => st_3_b1 (i % 16)
  | _ => []

def ht_3_b0 : Nat → Nat
  | 0 => 0x7f769f4
  | 1 => 0xec6ddb4
  | 2 => 0x11a344a1
  | 3 => 0x130c2408
  | 4 => 0x1e5ad578
  | 5 => 0x2c875f6f
  | 6 => 0x2f36c9b6
  | 7 => 0x4b0053c8
  | 8 => 0x51874b9a
  | 9 => 0x74d9f5f6
  | 10 => 0x7c359f44
  | 11 => 0x80045aef
  | 12 => 0x8c259442
  | 13 => 0x8fdcee1f
  | 14 => 0x9a253a55
  | 15 => 0x9bd21a5c
  | _ => 0
def ht_3_b1 : Nat → Nat
  | 0 => 0xdbe83ee9
  | 1 => 0xebf2d659
  | _ => 0
def ht_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_3_b0 (i % 16)
  | 1 => ht_3_b1 (i % 16)
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [11,20,28,37,43]
  | 1 => [9,12,20,24,37]
  | 2 => [9,20,28,36,37]
  | 3 => [12,16,28,41,43]
  | 4 => [8,20,28,37,43]
  | 5 => [7,12,20,24,43]
  | 6 => [9,12,20,28,37]
  | 7 => [12,20,31,37,43]
  | 8 => [12,20,31,36,43]
  | 9 => [12,20,29,37,43]
  | 10 => [12,20,36,37,43]
  | 11 => [12,20,25,37,43]
  | 12 => [12,20,31,43]
  | 13 => [12,20,28,37,38]
  | 14 => [4,12,20,37,43]
  | 15 => [12,20,28,34,37]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [12,20,28,37,44]
  | 1 => [12,19,28,37,43]
  | 2 => [12,17,28,37,43]
  | 3 => [12,20,28,37,46]
  | 4 => [7,9,20,28,37]
  | 5 => [12,20,35,37,43]
  | 6 => [12,20,27,37,43]
  | 7 => [12,20,21,37,43]
  | 8 => [9,12,20,36,37]
  | 9 => [9,20,36,37]
  | 10 => [12,20,33,37,43]
  | 11 => [12,20,24,37,43]
  | 12 => [12,20,28,31,43]
  | 13 => [12,20,32,37,43]
  | 14 => [12,20,28,37,43]
  | 15 => [9,20,36,37,43]
  | _ => []
def st_4_b2 : Nat → List Nat
  | 0 => [12,13,20,37,43]
  | 1 => [12,20,34,36,37]
  | 2 => [12,20,28,37,40]
  | 3 => [9,12,20,35,37]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | 2 => st_4_b2 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x5678fc
  | 1 => 0x8d8dcb
  | 2 => 0x2d1b177
  | 3 => 0x46f0bf6
  | 4 => 0xcb0f0eb
  | 5 => 0xf9a4e9e
  | 6 => 0x10d1578a
  | 7 => 0x1e2d98c8
  | 8 => 0x1f8a439c
  | 9 => 0x225f19f8
  | 10 => 0x23419d79
  | 11 => 0x2b43d1ba
  | 12 => 0x2f36c9b6
  | 13 => 0x35c85379
  | 14 => 0x3cfb43bc
  | 15 => 0x4eae918e
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x5c379092
  | 1 => 0x688ac3ec
  | 2 => 0x6e9c7485
  | 3 => 0x7b0cbde9
  | 4 => 0x7b703815
  | 5 => 0x7d4fb6c1
  | 6 => 0x8767e874
  | 7 => 0x8c479de6
  | 8 => 0x8e300e18
  | 9 => 0x8fdcee1f
  | 10 => 0x92cde780
  | 11 => 0x959f1d2c
  | 12 => 0xa22b8d0e
  | 13 => 0xa507f3fb
  | 14 => 0xa5e2e6eb
  | 15 => 0xbde0be25
  | _ => 0
def ht_4_b2 : Nat → Nat
  | 0 => 0xc4fe79e6
  | 1 => 0xcc0d481c
  | 2 => 0xce35c959
  | 3 => 0xe83e2760
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | 2 => ht_4_b2 (i % 16)
  | _ => 0

def st_5_b0 : Nat → List Nat
  | 0 => [12,20,28,37,39,43]
  | 1 => [12,20,28,37,43,47]
  | 2 => [12,20,24,28,37,43]
  | 3 => [7,12,20,28,37,43]
  | 4 => [9,12,20,28,37]
  | 5 => [3,12,28,37,43]
  | 6 => [1,12,20,28,37,43]
  | 7 => [12,20,36,37,43]
  | 8 => [2,12,20,37,43]
  | 9 => [0,12,20,28,37]
  | 10 => [9,12,20,28,37,43]
  | 11 => [12,18,20,28,37,43]
  | 12 => [0,12,20,28,37,43]
  | 13 => [12,20,28,37,43,48]
  | 14 => [12,20,26,28,37,43]
  | 15 => [12,20,24,37,43]
  | _ => []
def st_5_b1 : Nat → List Nat
  | 0 => [12,20,28,36,37,43]
  | 1 => [2,12,20,28,37,43]
  | 2 => [12,20,28,37,43]
  | 3 => [12,20,28,37,42,43]
  | 4 => [12,20,28,37,41,43]
  | 5 => [6,12,20,28,37,43]
  | 6 => [12,16,20,28,37,43]
  | 7 => [12,20,28,37,43,45]
  | 8 => [5,12,20,28,37,43]
  | 9 => [5,20,28,37,43]
  | _ => []
def st_5 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_5_b0 (i % 16)
  | 1 => st_5_b1 (i % 16)
  | _ => []

def ht_5_b0 : Nat → Nat
  | 0 => 0x3c1023
  | 1 => 0x322b61c
  | 2 => 0x893e084
  | 3 => 0xed4e76f
  | 4 => 0x10d1578a
  | 5 => 0x11927a61
  | 6 => 0x1249c6e8
  | 7 => 0x23419d79
  | 8 => 0x236d2b7b
  | 9 => 0x27b801ee
  | 10 => 0x3ed52790
  | 11 => 0x44608fe2
  | 12 => 0x55bbd1f4
  | 13 => 0x67d0cec2
  | 14 => 0x82092a6e
  | 15 => 0x959f1d2c
  | _ => 0
def ht_5_b1 : Nat → Nat
  | 0 => 0x963660d1
  | 1 => 0x9661eed3
  | 2 => 0xa5e2e6eb
  | 3 => 0xbef1a836
  | 4 => 0xbf98b147
  | 5 => 0xede69525
  | 6 => 0xf150752e
  | 7 => 0xf7570b67
  | 8 => 0xfab4a6ae
  | 9 => 0xfc6186b5
  | _ => 0
def ht_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_5_b0 (i % 16)
  | 1 => ht_5_b1 (i % 16)
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [12,20,28,37,43]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0xa5e2e6eb
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0 == dom_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0 goalM u ys) : RunD dom_x3_0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x3_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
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

namespace S_x3_1
def pairsG : List (Nat × Nat) := [(8, 11), (8, 14), (8, 25), (8, 41), (9, 11), (9, 14), (9, 25), (9, 41), (10, 11), (10, 14), (10, 25), (10, 41), (12, 11), (12, 14), (12, 25), (12, 41), (13, 11), (13, 14), (13, 25), (13, 41), (24, 11), (24, 14), (24, 25), (24, 41), (26, 11), (26, 14), (26, 25), (26, 41), (28, 11), (28, 14), (28, 25), (28, 41), (40, 11), (40, 14), (40, 25), (40, 41), (42, 11), (42, 14), (42, 25), (42, 41), (44, 11), (44, 14), (44, 25), (44, 41), (56, 11), (56, 14), (56, 25), (56, 41), (58, 11), (58, 14), (58, 25), (58, 41), (60, 11), (60, 14), (60, 25), (60, 41), (13, 15), (13, 27), (13, 29), (13, 30), (13, 31), (13, 43), (13, 45), (13, 46), (13, 47), (13, 57), (13, 59), (13, 61), (13, 62), (13, 63), (58, 15), (58, 27), (58, 29), (58, 30), (58, 31), (58, 43), (58, 45), (58, 46), (58, 47), (58, 57), (58, 59), (58, 61), (58, 62), (58, 63), (60, 15), (60, 27), (60, 29), (60, 30), (60, 31), (60, 43), (60, 45), (60, 46), (60, 47), (60, 57), (60, 59), (60, 61), (60, 62), (60, 63), (26, 27), (26, 30), (28, 29), (28, 30), (42, 43), (42, 46), (44, 45), (44, 46), (56, 57)]
def r1sG : List Nat := [8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 12, 13, 13, 13, 13, 24, 24, 24, 24, 26, 26, 26, 26, 28, 28, 28, 28, 40, 40, 40, 40, 42, 42, 42, 42, 44, 44, 44, 44, 56, 56, 56, 56, 58, 58, 58, 58, 60, 60, 60, 60, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 26, 26, 28, 28, 42, 42, 44, 44, 56]
def r2sG : List Nat := [11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 11, 14, 25, 41, 15, 27, 29, 30, 31, 43, 45, 46, 47, 57, 59, 61, 62, 63, 15, 27, 29, 30, 31, 43, 45, 46, 47, 57, 59, 61, 62, 63, 15, 27, 29, 30, 31, 43, 45, 46, 47, 57, 59, 61, 62, 63, 27, 30, 29, 30, 43, 46, 45, 46, 57]
def mpG : Nat := ((0x7ffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x3_1.map (· &&& dom_x3_1)
def goalM : Nat := goal_x3_1 &&& dom_x3_1
def wireAt : Nat → Nat
  | 0 => 0xaa00aa00aa00aa00
  | 1 => 0xcc00cc00cc00cc00
  | 2 => 0xf000f000f000f000
  | 3 => 0xff000000ff000000
  | 4 => 0xff00ff0000000000
  | 5 => 0xff00ff00ff000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => ((0x3f <<< 64) ||| 0xff000000000f00f0)
  | 1 => ((0xcc000fffc0 <<< 64) ||| 0xf00f00f000f00)
  | 2 => ((0x333fff0003f <<< 64) ||| 0xfff00f00f00ff000)
  | 3 => ((0x43fffffffc0 <<< 64) ||| 0xfff000fff00000)
  | 4 => ((0x7c3ffffffc0 <<< 64) ||| 0xffffff00000000)
  | 5 => ((0x7ffffffffc0 <<< 64) ||| 0xfffffffff00000)
  | _ => 0

def p2At : Nat → Nat
  | 0 => ((0x556f77bddef <<< 64) ||| 0x77dddddddddddddd)
  | 1 => ((0x2ef5bbd6ef5 <<< 64) ||| 0xbb33333333333333)
  | 2 => ((0x3bb9dde7779 <<< 64) ||| 0xdd22222222222222)
  | 3 => ((0x43fe1ef87be <<< 64) ||| 0x1e44444444444444)
  | 4 => ((0x7c3fe0ff83f <<< 64) ||| 0xe088888888888888)
  | 5 => ((0x7ffffefffbf <<< 64) ||| 0xfecccccccccccccc)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def st_3 : Nat → List Nat
  | 0 => [0,1,2,5]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x1da1bf3
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,1,2,3,4]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0xd9129671
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x3_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1 == dom_x3_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1 goalM u ys) : RunD dom_x3_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x3_1 roots_x3_1 goal_x3_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1 goal_x3_1 := by
    have h0 : isConstB dom_x3_1 goal_x3_1 = false := by decide +kernel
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
end S_x3_1
theorem low_x3_1 : Lower dom_x3_1 roots_x3_1 goal_x3_1 5 := S_x3_1.noCircuit

namespace S_x4_0
def pairsG : List (Nat × Nat) := [(0, 11), (0, 14), (0, 35), (0, 41), (1, 11), (1, 14), (1, 35), (1, 41), (2, 11), (2, 14), (2, 35), (2, 41), (3, 11), (3, 14), (3, 35), (3, 41), (4, 11), (4, 14), (4, 35), (4, 41), (5, 11), (5, 14), (5, 35), (5, 41), (6, 11), (6, 14), (6, 35), (6, 41), (7, 11), (7, 14), (7, 35), (7, 41), (8, 11), (8, 14), (8, 35), (8, 41), (9, 11), (9, 14), (9, 35), (9, 41), (10, 11), (10, 14), (10, 35), (10, 41), (12, 11), (12, 14), (12, 35), (12, 41), (13, 11), (13, 14), (13, 35), (13, 41), (32, 11), (32, 14), (32, 35), (32, 41), (33, 11), (33, 14), (33, 35), (33, 41), (34, 11), (34, 14), (34, 35), (34, 41), (36, 11), (36, 14), (36, 35), (36, 41), (37, 11), (37, 14), (37, 35), (37, 41), (38, 11), (38, 14), (38, 35), (38, 41), (40, 11), (40, 14), (40, 35), (40, 41), (42, 11), (42, 14), (42, 35), (42, 41), (44, 11), (44, 14), (44, 35), (44, 41), (7, 15), (7, 39), (7, 43), (7, 45), (7, 46), (7, 47), (13, 15), (13, 39), (13, 43), (13, 45), (13, 46), (13, 47), (37, 15), (37, 39), (37, 43), (37, 45), (37, 46), (37, 47), (38, 15), (38, 39), (38, 43), (38, 45), (38, 46), (38, 47), (42, 15), (42, 39), (42, 43), (42, 45), (42, 46), (42, 47), (44, 15), (44, 39), (44, 43), (44, 45), (44, 46), (44, 47)]
def r1sG : List Nat := [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 12, 13, 13, 13, 13, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 40, 40, 40, 40, 42, 42, 42, 42, 44, 44, 44, 44, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44]
def r2sG : List Nat := [11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 11, 14, 35, 41, 15, 39, 43, 45, 46, 47, 15, 39, 43, 45, 46, 47, 15, 39, 43, 45, 46, 47, 15, 39, 43, 45, 46, 47, 15, 39, 43, 45, 46, 47, 15, 39, 43, 45, 46, 47]
def mpG : Nat := ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x4_0.map (· &&& dom_x4_0)
def goalM : Nat := goal_x4_0 &&& dom_x4_0
def wireAt_b0 : Nat → Nat
  | 0 => 0xffff
  | 1 => 0xf0f00000f0f
  | 2 => 0x333300003333
  | 3 => 0x505000005050
  | 4 => 0x555500005555
  | 5 => 0x888800008888
  | 6 => 0xa0a00000a0a0
  | 7 => 0xaa000000aa00
  | 8 => 0xaa880000aa88
  | 9 => 0xaaaa00000000
  | 10 => 0xaaaa00008800
  | 11 => 0xaaaa00008888
  | 12 => 0xaaaa0000aaaa
  | 13 => 0xc0000000c000
  | 14 => 0xc0c00000c0c0
  | 15 => 0xc8c80000c8c8
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0xcc000000cc00
  | 1 => 0xcccc0000cccc
  | 2 => 0xe0e00000e0e0
  | 3 => 0xea000000ea00
  | 4 => 0xeaaa0000eaaa
  | 5 => 0xeaea0000eaea
  | 6 => 0xee000000ee00
  | 7 => 0xeeee00000000
  | 8 => 0xf0000000f000
  | 9 => 0xf0c00000f0c0
  | 10 => 0xf0f000000000
  | 11 => 0xf0f00000f000
  | 12 => 0xf0f00000f0f0
  | 13 => 0xf3f30000f3f3
  | 14 => 0xfa000000fa00
  | 15 => 0xfaaa0000faaa
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xfaf00000faf0
  | 1 => 0xfafa00000000
  | 2 => 0xfafa0000f0f0
  | 3 => 0xfafa0000fafa
  | 4 => 0xff0000000000
  | 5 => 0xff000000cc00
  | 6 => 0xff000000ff00
  | 7 => 0xffaa0000ffaa
  | 8 => 0xffcc00000000
  | 9 => 0xffcc0000ffcc
  | 10 => 0xfff00000fff0
  | 11 => 0xffff00000000
  | 12 => 0xffff00005555
  | 13 => 0xffff0000aaaa
  | 14 => 0xffff0000cc00
  | 15 => 0xffff0000cccc
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xffff0000f0f0
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => ((0xfff000000 <<< 64) ||| 0xfffffffffffff)
  | 1 => ((0x3f0000000ff000 <<< 64) ||| 0xfff00fff0000ffff)
  | 2 => ((0xfc003ffc0f0f0ff <<< 64) ||| 0xffff0ff00ff00ff)
  | 3 => ((0xfc0fc0000f00f0f <<< 64) ||| 0xf0000f0f0000)
  | 4 => ((0xffffc0000ffff0f <<< 64) ||| 0xf0f0ff0f0f0f0f0f)
  | 5 => ((0x3f000000 <<< 64) ||| 0xf000f000)
  | 6 => ((0x3ffff0000f0 <<< 64) ||| 0xf0000f0f00000)
  | 7 => ((0xfc0000000 <<< 64) ||| 0xf00f000000000)
  | 8 => ((0xfff000000 <<< 64) ||| 0xf00f0f000f000)
  | 9 => ((0x3f0000000f0 <<< 64) ||| 0xf00000000000000)
  | 10 => ((0x3f0000000f0 <<< 64) ||| 0xf00000000000000)
  | 11 => ((0x3f03f0000f0 <<< 64) ||| 0xf000000f000f000)
  | 12 => ((0x3ffff0000f0 <<< 64) ||| 0xf0f00f0f0f0f0f0)
  | 13 => 0
  | 14 => ((0xfc003f000f00 <<< 64) ||| 0xff000000)
  | 15 => ((0xfc003f000f00 <<< 64) ||| 0xff00f000)
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => ((0x3f0000000f0000 <<< 64) ||| 0xf0000000000)
  | 1 => ((0x3ffc003f0f0f00 <<< 64) ||| 0xf0000f00ff00ff00)
  | 2 => ((0xffffff000ff0 <<< 64) ||| 0xf0000fff00000)
  | 3 => ((0xfc0000000 <<< 64) ||| 0xf00f000000000)
  | 4 => ((0x3ffff0000f0 <<< 64) ||| 0xf0f00f0f0f0f0f0)
  | 5 => ((0xffffff000ff0 <<< 64) ||| 0xf0f00f0fff0f0f0)
  | 6 => ((0x3f000fc00f0000 <<< 64) ||| 0xf0ff000000000)
  | 7 => ((0x3ffff0000f0ff0 <<< 64) ||| 0xff00000000000000)
  | 8 => ((0xfc0000fc0f00000 <<< 64) ||| 0xff00000000000)
  | 9 => ((0xfc0fc0ffff00f00 <<< 64) ||| 0xff000ff000000)
  | 10 => ((0xfc0fff000f00fff <<< 64) ||| 0)
  | 11 => ((0xfc0ffffc0f00fff <<< 64) ||| 0xff00000000000)
  | 12 => ((0xfc0fffffff00fff <<< 64) ||| 0xff000ffff0000)
  | 13 => ((0xfc0fffffff0ffff <<< 64) ||| 0xffff0ffffff00ff)
  | 14 => ((0xfc0000fc0f00000 <<< 64) ||| 0xff0f000000000)
  | 15 => ((0xfc003fffff000f0 <<< 64) ||| 0xf0ff0f0f0f0f0f0)
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => ((0xfc0fffffff00fff <<< 64) ||| 0xff0f0ffff0000)
  | 1 => ((0xfc0fff000f00fff <<< 64) ||| 0xf00000000000000)
  | 2 => ((0xfc0fffffff00fff <<< 64) ||| 0xf0ff000ffff0000)
  | 3 => ((0xfc0fffffff00fff <<< 64) ||| 0xf0ff0f0fffff0f0)
  | 4 => ((0xfff000000fff000 <<< 64) ||| 0)
  | 5 => ((0xfff000000fff000 <<< 64) ||| 0xf0000000000)
  | 6 => ((0xfff000fc0fff000 <<< 64) ||| 0xfffff00000000)
  | 7 => ((0xfff03fffffff0f0 <<< 64) ||| 0xf0ffffff0f0f0f0)
  | 8 => ((0xffffc0000ffff00 <<< 64) ||| 0xf000000000000000)
  | 9 => ((0xffffc0fffffff00 <<< 64) ||| 0xf00fffffff00ff00)
  | 10 => ((0xfffffffffffffff <<< 64) ||| 0xfffffffff0000)
  | 11 => ((0xffffff000ffffff <<< 64) ||| 0xfff0000000000000)
  | 12 => ((0xffffff000ffffff <<< 64) ||| 0xfff0ff0f0f0f0f0f)
  | 13 => ((0xfffffffffffffff <<< 64) ||| 0xffff00f0f0f0f0f0)
  | 14 => ((0xffffff000ffffff <<< 64) ||| 0xfff00f0000000000)
  | 15 => ((0xffffff03fffffff <<< 64) ||| 0xfff00f00ff00ff00)
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => ((0xfffffffffffffff <<< 64) ||| 0xfffff000ffff0000)
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => ((0x41041041333333 <<< 64) ||| 0x3333333333333333)
  | 1 => ((0x104104104dddddd <<< 64) ||| 0xdddddddddddddddd)
  | 2 => ((0x208208208888888 <<< 64) ||| 0x8888888888888888)
  | 3 => ((0x410410410222222 <<< 64) ||| 0x2222222222222222)
  | 4 => ((0x410410410222222 <<< 64) ||| 0x2222222222222222)
  | 5 => ((0x9e79e79e7555555 <<< 64) ||| 0x5555555555555555)
  | 6 => ((0xaebaebaeb000000 <<< 64) ||| 0)
  | 7 => ((0xb6db6db6d999999 <<< 64) ||| 0x9999999999999999)
  | 8 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 9 => ((0xbaebaebaecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 10 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 11 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 12 => ((0xbefbefbefdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 13 => ((0xc71c71c71222222 <<< 64) ||| 0x2222222222222222)
  | 14 => ((0xcf3cf3cf3222222 <<< 64) ||| 0x2222222222222222)
  | 15 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => ((0xd75d75d75333333 <<< 64) ||| 0x3333333333333333)
  | 1 => ((0xdf7df7df7777777 <<< 64) ||| 0x7777777777777777)
  | 2 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 3 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 4 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 5 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 6 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 7 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 8 => ((0xe79e79e79222222 <<< 64) ||| 0x2222222222222222)
  | 9 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 10 => ((0xebaebaeba000000 <<< 64) ||| 0)
  | 11 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 12 => ((0xefbefbefb222222 <<< 64) ||| 0x2222222222222222)
  | 13 => ((0xefbefbefbaaaaaa <<< 64) ||| 0xaaaaaaaaaaaaaaaa)
  | 14 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 15 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => ((0xfffffffffbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 1 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 2 => ((0xfffffffffeeeeee <<< 64) ||| 0xeeeeeeeeeeeeeeee)
  | 3 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 4 => ((0xf3cf3cf3c888888 <<< 64) ||| 0x8888888888888888)
  | 5 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 6 => ((0xf7df7df7dbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 7 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 8 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 9 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 10 => ((0xfffffffffbbbbbb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 11 => ((0xfbefbefbecccccc <<< 64) ||| 0xcccccccccccccccc)
  | 12 => ((0xfbefbefbeeeeeee <<< 64) ||| 0xeeeeeeeeeeeeeeee)
  | 13 => ((0xfffffffffdddddd <<< 64) ||| 0xdddddddddddddddd)
  | 14 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 15 => ((0xfffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => ((0xfffffffffeeeeee <<< 64) ||| 0xeeeeeeeeeeeeeeee)
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 3
  | 3 => 18
  | 4 => 36
  | 5 => 26
  | 6 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [9,17,19]
  | 1 => [9,15,38]
  | 2 => [9,15,30]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x68fce61
  | 1 => 0x5b5b376c
  | 2 => 0xe5b00ae9
  | _ => 0

def st_3_b0 : Nat → List Nat
  | 0 => [9,15,38,43]
  | 1 => [7,9,17,24]
  | 2 => [12,15,33,38]
  | 3 => [9,17,21,38]
  | 4 => [9,17,32,38]
  | 5 => [9,15,17,38]
  | 6 => [9,12,15,38]
  | 7 => [9,17,28,30]
  | 8 => [10,17,28,38]
  | 9 => [9,17,30,35]
  | 10 => [9,15,38]
  | 11 => [17,20,38,43]
  | 12 => [12,15,30,43]
  | 13 => [12,17,30,43]
  | 14 => [12,17,19,43]
  | 15 => [8,16,28,43]
  | _ => []
def st_3_b1 : Nat → List Nat
  | 0 => [9,17,35,38]
  | 1 => [12,16,28,40]
  | _ => []
def st_3 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_3_b0 (i % 16)
  | 1 => st_3_b1 (i % 16)
  | _ => []

def ht_3_b0 : Nat → Nat
  | 0 => 0x11de08a
  | 1 => 0xe14f068
  | 2 => 0xf242efd
  | 3 => 0xf2e5725
  | 4 => 0x1711ebed
  | 5 => 0x1ebf4646
  | 6 => 0x269caabd
  | 7 => 0x2e4a512a
  | 8 => 0x45cc1dc4
  | 9 => 0x4dfafd59
  | 10 => 0x5b5b376c
  | 11 => 0x6159a1e7
  | 12 => 0x7d11fbb5
  | 13 => 0x887dea5d
  | 14 => 0x9df1bf2d
  | 15 => 0xbf384602
  | _ => 0
def ht_3_b1 : Nat → Nat
  | 0 => 0xc3a629dc
  | 1 => 0xc538e091
  | _ => 0
def ht_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_3_b0 (i % 16)
  | 1 => ht_3_b1 (i % 16)
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [9,17,28,35,38]
  | 1 => [12,17,23,28,38]
  | 2 => [12,17,28,38,44]
  | 3 => [12,17,31,38,43]
  | 4 => [12,17,25,38,43]
  | 5 => [12,17,28,37,43]
  | 6 => [12,15,28,38,43]
  | 7 => [8,17,28,38,43]
  | 8 => [12,17,28,38,40]
  | 9 => [12,17,28,38,43]
  | 10 => [7,9,17,28,38]
  | 11 => [12,17,27,38,43]
  | 12 => [12,15,35,38,43]
  | 13 => [12,17,18,38,43]
  | 14 => [12,17,30,38,43]
  | 15 => [12,17,28,33,38]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [12,17,35,38,43]
  | 1 => [11,17,28,38,43]
  | 2 => [12,17,29,38,43]
  | 3 => [9,17,35,38,43]
  | 4 => [9,12,17,28,38]
  | 5 => [12,13,17,38,43]
  | 6 => [12,17,33,35,38]
  | 7 => [12,17,30,43]
  | 8 => [9,12,17,35,38]
  | 9 => [7,12,17,24,43]
  | 10 => [12,17,32,38,43]
  | 11 => [12,14,17,38,43]
  | 12 => [12,17,34,38,43]
  | 13 => [3,12,17,38,43]
  | 14 => [9,17,35,38]
  | 15 => [12,17,22,28,43]
  | _ => []
def st_4_b2 : Nat → List Nat
  | 0 => [12,16,28,41,43]
  | 1 => [12,17,28,38,46]
  | 2 => [9,12,14,17,38]
  | 3 => [9,12,17,34,38]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | 2 => st_4_b2 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0xd48175
  | 1 => 0xaf1ee9b
  | 2 => 0xfa8ef62
  | 3 => 0x109e83bb
  | 4 => 0x16b4c83a
  | 5 => 0x22616193
  | 6 => 0x2feb7fd1
  | 7 => 0x3029c4c7
  | 8 => 0x362a5f56
  | 9 => 0x3b576e79
  | 10 => 0x4ad35a45
  | 11 => 0x4cf6d8ee
  | 12 => 0x4f9c2c00
  | 13 => 0x506e7f2e
  | 14 => 0x523ed5f4
  | 15 => 0x57be753e
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x5b081aa8
  | 1 => 0x5ba028a8
  | 2 => 0x64175001
  | 3 => 0x6968d2fa
  | 4 => 0x6f36f0fe
  | 5 => 0x70f3e33f
  | 6 => 0x776f216d
  | 7 => 0x887dea5d
  | 8 => 0x8ee79d2d
  | 9 => 0xa576e134
  | 10 => 0xae73dcb9
  | 11 => 0xaeeb5503
  | 12 => 0xbc0fc686
  | 13 => 0xc13f19d5
  | 14 => 0xc3a629dc
  | 15 => 0xc4efad0f
  | _ => 0
def ht_4_b2 : Nat → Nat
  | 0 => 0xcb17515e
  | 1 => 0xd51358c8
  | 2 => 0xe2cad788
  | 3 => 0xefef490b
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | 2 => ht_4_b2 (i % 16)
  | _ => 0

def st_5_b0 : Nat → List Nat
  | 0 => [12,17,28,38,43,48]
  | 1 => [12,17,24,28,38,43]
  | 2 => [4,17,28,38,43]
  | 3 => [1,12,17,28,38,43]
  | 4 => [5,12,17,28,38,43]
  | 5 => [9,12,17,28,38,43]
  | 6 => [12,17,26,28,38,43]
  | 7 => [12,17,28,38,43]
  | 8 => [12,17,28,38,41,43]
  | 9 => [12,17,28,38,43,47]
  | 10 => [2,12,17,28,38,43]
  | 11 => [12,16,17,28,38,43]
  | 12 => [12,17,35,38,43]
  | 13 => [12,17,28,38,39,43]
  | 14 => [12,17,28,38,43,45]
  | 15 => [9,12,17,28,38]
  | _ => []
def st_5_b1 : Nat → List Nat
  | 0 => [2,12,28,38,43]
  | 1 => [0,12,17,28,38,43]
  | 2 => [12,17,28,35,38,43]
  | 3 => [12,17,28,36,38,43]
  | 4 => [12,14,17,38,43]
  | 5 => [12,17,28,38,42,43]
  | 6 => [1,12,17,38,43]
  | 7 => [4,12,17,28,38,43]
  | 8 => [0,12,17,28,38]
  | 9 => [6,12,17,28,38,43]
  | _ => []
def st_5 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_5_b0 (i % 16)
  | 1 => st_5_b1 (i % 16)
  | _ => []

def ht_5_b0 : Nat → Nat
  | 0 => 0x5616d1d
  | 1 => 0x58847cc
  | 2 => 0x58fe465
  | 3 => 0xbf0396e
  | 4 => 0x14de6d04
  | 5 => 0x14f99a1c
  | 6 => 0x2c66de41
  | 7 => 0x3b576e79
  | 8 => 0x3c08d023
  | 9 => 0x3c6da0a3
  | 10 => 0x3f42ac8c
  | 11 => 0x578aea25
  | 12 => 0x5b081aa8
  | 13 => 0x67219c70
  | 14 => 0x6bca2ef0
  | 15 => 0x6f36f0fe
  | _ => 0
def ht_5_b1 : Nat → Nat
  | 0 => 0x7bde9db2
  | 1 => 0x7f3856a2
  | 2 => 0x98367241
  | 3 => 0xa2db35a4
  | 4 => 0xaeeb5503
  | 5 => 0xbcaa8a54
  | 6 => 0xcec1e1d5
  | 7 => 0xd0d157b6
  | 8 => 0xd975ad84
  | 9 => 0xdb303c9f
  | _ => 0
def ht_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_5_b0 (i % 16)
  | 1 => ht_5_b1 (i % 16)
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [12,17,28,38,43]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0x3b576e79
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0 == dom_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0 goalM u ys) : RunD dom_x4_0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x4_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x4_0 roots_x4_0 goal_x4_0 7 := by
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
theorem low_x4_0 : Lower dom_x4_0 roots_x4_0 goal_x4_0 7 := S_x4_0.noCircuit

namespace S_x4_1
def pairsG : List (Nat × Nat) := [(16, 19), (16, 22), (16, 25), (16, 49), (17, 19), (17, 22), (17, 25), (17, 49), (18, 19), (18, 22), (18, 25), (18, 49), (20, 19), (20, 22), (20, 25), (20, 49), (21, 19), (21, 22), (21, 25), (21, 49), (24, 19), (24, 22), (24, 25), (24, 49), (26, 19), (26, 22), (26, 25), (26, 49), (28, 19), (28, 22), (28, 25), (28, 49), (48, 19), (48, 22), (48, 25), (48, 49), (50, 19), (50, 22), (50, 25), (50, 49), (52, 19), (52, 22), (52, 25), (52, 49), (56, 19), (56, 22), (56, 25), (56, 49), (58, 19), (58, 22), (58, 25), (58, 49), (60, 19), (60, 22), (60, 25), (60, 49), (21, 23), (21, 27), (21, 29), (21, 30), (21, 31), (21, 51), (21, 53), (21, 54), (21, 55), (21, 57), (21, 59), (21, 61), (21, 62), (21, 63), (58, 23), (58, 27), (58, 29), (58, 30), (58, 31), (58, 51), (58, 53), (58, 54), (58, 55), (58, 57), (58, 59), (58, 61), (58, 62), (58, 63), (60, 23), (60, 27), (60, 29), (60, 30), (60, 31), (60, 51), (60, 53), (60, 54), (60, 55), (60, 57), (60, 59), (60, 61), (60, 62), (60, 63), (26, 27), (26, 30), (28, 29), (28, 30), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57)]
def r1sG : List Nat := [16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 20, 20, 20, 20, 21, 21, 21, 21, 24, 24, 24, 24, 26, 26, 26, 26, 28, 28, 28, 28, 48, 48, 48, 48, 50, 50, 50, 50, 52, 52, 52, 52, 56, 56, 56, 56, 58, 58, 58, 58, 60, 60, 60, 60, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 26, 26, 28, 28, 50, 50, 52, 52, 56]
def r2sG : List Nat := [19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 19, 22, 25, 49, 23, 27, 29, 30, 31, 51, 53, 54, 55, 57, 59, 61, 62, 63, 23, 27, 29, 30, 31, 51, 53, 54, 55, 57, 59, 61, 62, 63, 23, 27, 29, 30, 31, 51, 53, 54, 55, 57, 59, 61, 62, 63, 27, 30, 29, 30, 51, 54, 53, 54, 57]
def mpG : Nat := ((0x7ffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x4_1.map (· &&& dom_x4_1)
def goalM : Nat := goal_x4_1 &&& dom_x4_1
def wireAt : Nat → Nat
  | 0 => 0xaaaa0000aaaa0000
  | 1 => 0xcccc0000cccc0000
  | 2 => 0xf0f00000f0f00000
  | 3 => 0xff000000ff000000
  | 4 => 0xffff000000000000
  | 5 => 0xffff0000ff000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => ((0x3f <<< 64) ||| 0xff000000000f00f0)
  | 1 => ((0xcc000fffc0 <<< 64) ||| 0xf00f00f000f00)
  | 2 => ((0x333fff0003f <<< 64) ||| 0xfff00f00f00ff000)
  | 3 => ((0x43fffffffc0 <<< 64) ||| 0xfff000fff00000)
  | 4 => ((0x7c3ffffffc0 <<< 64) ||| 0xffffff00000000)
  | 5 => ((0x7ffffffffc0 <<< 64) ||| 0xfffffffff00000)
  | _ => 0

def p2At : Nat → Nat
  | 0 => ((0x556f77bddef <<< 64) ||| 0x77dddddddddddddd)
  | 1 => ((0x2ef5bbd6ef5 <<< 64) ||| 0xbb33333333333333)
  | 2 => ((0x3bb9dde7779 <<< 64) ||| 0xdd22222222222222)
  | 3 => ((0x43fe1ef87be <<< 64) ||| 0x1e44444444444444)
  | 4 => ((0x7c3fe0ff83f <<< 64) ||| 0xe088888888888888)
  | 5 => ((0x7ffffefffbf <<< 64) ||| 0xfecccccccccccccc)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def st_3 : Nat → List Nat
  | 0 => [0,1,2,5]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0xbd640fdb
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,1,2,3,4]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0x6eb47690
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x4_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1 == dom_x4_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1 goalM u ys) : RunD dom_x4_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x4_1 roots_x4_1 goal_x4_1 5 := by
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
theorem low_x4_1 : Lower dom_x4_1 roots_x4_1 goal_x4_1 5 := S_x4_1.noCircuit

namespace S_x5_0
def pairsG : List (Nat × Nat) := [(0, 11), (0, 14), (0, 19), (0, 22), (0, 25), (1, 11), (1, 14), (1, 19), (1, 22), (1, 25), (2, 11), (2, 14), (2, 19), (2, 22), (2, 25), (3, 11), (3, 14), (3, 19), (3, 22), (3, 25), (4, 11), (4, 14), (4, 19), (4, 22), (4, 25), (5, 11), (5, 14), (5, 19), (5, 22), (5, 25), (6, 11), (6, 14), (6, 19), (6, 22), (6, 25), (7, 11), (7, 14), (7, 19), (7, 22), (7, 25), (8, 11), (8, 14), (8, 19), (8, 22), (8, 25), (9, 11), (9, 14), (9, 19), (9, 22), (9, 25), (10, 11), (10, 14), (10, 19), (10, 22), (10, 25), (12, 11), (12, 14), (12, 19), (12, 22), (12, 25), (13, 11), (13, 14), (13, 19), (13, 22), (13, 25), (16, 11), (16, 14), (16, 19), (16, 22), (16, 25), (17, 11), (17, 14), (17, 19), (17, 22), (17, 25), (18, 11), (18, 14), (18, 19), (18, 22), (18, 25), (20, 11), (20, 14), (20, 19), (20, 22), (20, 25), (21, 11), (21, 14), (21, 19), (21, 22), (21, 25), (24, 11), (24, 14), (24, 19), (24, 22), (24, 25), (26, 11), (26, 14), (26, 19), (26, 22), (26, 25), (28, 11), (28, 14), (28, 19), (28, 22), (28, 25), (7, 15), (7, 23), (7, 27), (7, 29), (7, 30), (7, 31), (13, 15), (13, 23), (13, 27), (13, 29), (13, 30), (13, 31), (21, 15), (21, 23), (21, 27), (21, 29), (21, 30), (21, 31), (26, 15), (26, 23), (26, 27), (26, 29), (26, 30), (26, 31), (28, 15), (28, 23), (28, 27), (28, 29), (28, 30), (28, 31)]
def r1sG : List Nat := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 21, 21, 21, 21, 21, 21, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28]
def r2sG : List Nat := [11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 11, 14, 19, 22, 25, 15, 23, 27, 29, 30, 31, 15, 23, 27, 29, 30, 31, 15, 23, 27, 29, 30, 31, 15, 23, 27, 29, 30, 31, 15, 23, 27, 29, 30, 31]
def mpG : Nat := ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x5_0.map (· &&& dom_x5_0)
def goalM : Nat := goal_x5_0 &&& dom_x5_0
def wireAt_b0 : Nat → Nat
  | 0 => 0xffff
  | 1 => 0xf0f0f0f
  | 2 => 0x33333333
  | 3 => 0x50505050
  | 4 => 0x55555555
  | 5 => 0x88888888
  | 6 => 0xa0a0a0a0
  | 7 => 0xaa00aa00
  | 8 => 0xaa88aa88
  | 9 => 0xaaaaaa00
  | 10 => 0xaaaaaaaa
  | 11 => 0xc0c0c0c0
  | 12 => 0xc8c8c8c8
  | 13 => 0xcccc0000
  | 14 => 0xcccccc00
  | 15 => 0xcccccccc
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0xe0e0e0e0
  | 1 => 0xea00ea00
  | 2 => 0xeaea0000
  | 3 => 0xeaeaeaea
  | 4 => 0xee00ee00
  | 5 => 0xeeee0000
  | 6 => 0xeeeeeeee
  | 7 => 0xf000f000
  | 8 => 0xf0f0c0c0
  | 9 => 0xf0f0f000
  | 10 => 0xf0f0f0f0
  | 11 => 0xf3f3f3f3
  | 12 => 0xf8f8f8f8
  | 13 => 0xfa00fa00
  | 14 => 0xfaf0faf0
  | 15 => 0xfafa0000
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xfafafafa
  | 1 => 0xfcfcfcfc
  | 2 => 0xff000000
  | 3 => 0xff00ff00
  | 4 => 0xffaaffaa
  | 5 => 0xffcc0000
  | 6 => 0xffccff00
  | 7 => 0xffccffcc
  | 8 => 0xfff0fff0
  | 9 => 0xffff0000
  | 10 => 0xffffff00
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => ((0x1ffe0000000001 <<< 64) ||| 0xffffffffffffffff)
  | 1 => ((((0x1 <<< 64) ||| 0xf800000ffc00fffe) <<< 64) ||| 0x7fff00000fffff)
  | 2 => ((((0x7e <<< 64) ||| 0x7ff81f07fff07ff) <<< 64) ||| 0xff83ff003ff003ff)
  | 3 => ((((0x7e <<< 64) ||| 0x1f0001f0000) <<< 64) ||| 0xf800007c1f00000)
  | 4 => ((((0x7f <<< 64) ||| 0xf80001fffc1ff83e) <<< 64) ||| 0xffc1f07c1f07c1f)
  | 5 => ((0x7e0000000000 <<< 64) ||| 0xf8000f8000)
  | 6 => ((0x7fffe0003e00001 <<< 64) ||| 0xf00000f83e000000)
  | 7 => ((0x1f800000000001 <<< 64) ||| 0xf003e00000000000)
  | 8 => ((0x1ffe0000000001 <<< 64) ||| 0xf003e0f8000f8000)
  | 9 => ((0x7ff800003e007c1 <<< 64) ||| 0xf003e00000000000)
  | 10 => ((0x7fffe0003e007c1 <<< 64) ||| 0xf003e0f83e0f83e0)
  | 11 => ((0x7e0000000000 <<< 64) ||| 0xffc0000000)
  | 12 => ((0x7e0000000000 <<< 64) ||| 0xffc00f8000)
  | 13 => ((((0x1 <<< 64) ||| 0xf800000f8000f800) <<< 64) ||| 0)
  | 14 => ((((0x1 <<< 64) ||| 0xf800000f8000f800) <<< 64) ||| 0x7c000000000000)
  | 15 => ((((0x1 <<< 64) ||| 0xf8007e0f8000f800) <<< 64) ||| 0x7c00ffc00ffc00)
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => ((0x7fffe0003e00001 <<< 64) ||| 0xf00000fffe000000)
  | 1 => ((0x1f800000000001 <<< 64) ||| 0xf003e00000000000)
  | 2 => ((0x7e0000003e007c0 <<< 64) ||| 0)
  | 3 => ((0x7fffe0003e007c1 <<< 64) ||| 0xf003e0fffe0f83e0)
  | 4 => ((((0x1 <<< 64) ||| 0xf81f800f80000001) <<< 64) ||| 0xf07fe00000000000)
  | 5 => ((((0x1 <<< 64) ||| 0xffe0000f83e0ffc0) <<< 64) ||| 0)
  | 6 => ((((0x1 <<< 64) ||| 0xfffffe0f83e0ffc1) <<< 64) ||| 0xf07fe0fffe0fffe0)
  | 7 => ((((0x7e <<< 64) ||| 0x1f81f000000001) <<< 64) ||| 0xff80000000000000)
  | 8 => ((((0x7e <<< 64) ||| 0x7e07ff003ff0000) <<< 64) ||| 0xffc0000000)
  | 9 => ((((0x7e <<< 64) ||| 0x7ff81f003ff0001) <<< 64) ||| 0xff80000000000000)
  | 10 => ((((0x7e <<< 64) ||| 0x7fffff003ff0001) <<< 64) ||| 0xff8000fffff00000)
  | 11 => ((((0x7e <<< 64) ||| 0x7fffff07fff07ff) <<< 64) ||| 0xff83fffffff003ff)
  | 12 => ((((0x7e <<< 64) ||| 0x7fffff003ff0001) <<< 64) ||| 0xff8000ffffff8000)
  | 13 => ((((0x7e <<< 64) ||| 0x1f81f000000001) <<< 64) ||| 0xff83e00000000000)
  | 14 => ((((0x7e <<< 64) ||| 0x7fffff003ff0001) <<< 64) ||| 0xff83e0fffff00000)
  | 15 => ((((0x7e <<< 64) ||| 0x7e001f003ff07c0) <<< 64) ||| 0)
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => ((((0x7e <<< 64) ||| 0x7fffff003ff07c1) <<< 64) ||| 0xff83e0ffffff83e0)
  | 1 => ((((0x7f <<< 64) ||| 0xffffffff83fff801) <<< 64) ||| 0xfffc00fffffffc00)
  | 2 => ((((0x7f <<< 64) ||| 0xf80001fffc000000) <<< 64) ||| 0)
  | 3 => ((((0x7f <<< 64) ||| 0xf81f81fffc000001) <<< 64) ||| 0xffffff0000000000)
  | 4 => ((((0x7f <<< 64) ||| 0xffffffffffe007c1) <<< 64) ||| 0xfffffff83e0f83e0)
  | 5 => ((((0x7f <<< 64) ||| 0xf80001fffc00f800) <<< 64) ||| 0)
  | 6 => ((((0x7f <<< 64) ||| 0xf81f81fffc00f801) <<< 64) ||| 0xffffff0000000000)
  | 7 => ((((0x7f <<< 64) ||| 0xf81ffffffc00f801) <<< 64) ||| 0xffffffffc00ffc00)
  | 8 => ((((0x7f <<< 64) ||| 0xffffffffffff0001) <<< 64) ||| 0xfffffffffff00000)
  | 9 => ((((0x7f <<< 64) ||| 0xffe001fffffffffe) <<< 64) ||| 0)
  | 10 => ((((0x7f <<< 64) ||| 0xffff81ffffffffff) <<< 64) ||| 0xffffff0000000000)
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => ((((0x2 <<< 64) ||| 0x82082318c6318c6) <<< 64) ||| 0x318c6318c6318c63)
  | 1 => ((((0x8 <<< 64) ||| 0x2082095ad6b5ad6b) <<< 64) ||| 0x5ad6b5ad6b5ad6b5)
  | 2 => ((((0x10 <<< 64) ||| 0x4104110842108421) <<< 64) ||| 0x842108421084210)
  | 3 => ((((0x20 <<< 64) ||| 0x820820a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 4 => ((((0x20 <<< 64) ||| 0x820820a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 5 => ((((0x4f <<< 64) ||| 0x3cf3ce5294a5294a) <<< 64) ||| 0x5294a5294a5294a5)
  | 6 => ((((0x57 <<< 64) ||| 0x5d75d60000000000) <<< 64) ||| 0)
  | 7 => ((((0x5b <<< 64) ||| 0x6db6db18c6318c63) <<< 64) ||| 0x18c6318c6318c631)
  | 8 => ((((0x5f <<< 64) ||| 0x7df7df5ad6b5ad6b) <<< 64) ||| 0x5ad6b5ad6b5ad6b5)
  | 9 => ((((0x5f <<< 64) ||| 0x7df7df5ad6b5ad6b) <<< 64) ||| 0x5ad6b5ad6b5ad6b5)
  | 10 => ((((0x5f <<< 64) ||| 0x7df7df5ad6b5ad6b) <<< 64) ||| 0x5ad6b5ad6b5ad6b5)
  | 11 => ((((0x67 <<< 64) ||| 0x9e79e6a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 12 => ((((0x6f <<< 64) ||| 0xbefbeef7bdef7bde) <<< 64) ||| 0xf7bdef7bdef7bdef)
  | 13 => ((((0x6d <<< 64) ||| 0xb6db6cc6318c6318) <<< 64) ||| 0xc6318c6318c6318c)
  | 14 => ((((0x6f <<< 64) ||| 0xbefbeef7bdef7bde) <<< 64) ||| 0xf7bdef7bdef7bdef)
  | 15 => ((((0x6f <<< 64) ||| 0xbefbeef7bdef7bde) <<< 64) ||| 0xf7bdef7bdef7bdef)
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => ((((0x77 <<< 64) ||| 0xdf7df6a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 1 => ((((0x7b <<< 64) ||| 0xefbefb39ce739ce7) <<< 64) ||| 0x39ce739ce739ce73)
  | 2 => ((((0x7d <<< 64) ||| 0xf7df7dce739ce739) <<< 64) ||| 0xce739ce739ce739c)
  | 3 => ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 4 => ((((0x7b <<< 64) ||| 0xefbefb39ce739ce7) <<< 64) ||| 0x39ce739ce739ce73)
  | 5 => ((((0x7d <<< 64) ||| 0xf7df7dce739ce739) <<< 64) ||| 0xce739ce739ce739c)
  | 6 => ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 7 => ((((0x73 <<< 64) ||| 0xcf3cf22108421084) <<< 64) ||| 0x2108421084210842)
  | 8 => ((((0x77 <<< 64) ||| 0xdf7df6a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 9 => ((((0x77 <<< 64) ||| 0xdf7df6a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 10 => ((((0x77 <<< 64) ||| 0xdf7df6a5294a5294) <<< 64) ||| 0xa5294a5294a5294a)
  | 11 => ((((0x77 <<< 64) ||| 0xdf7df7ad6b5ad6b5) <<< 64) ||| 0xad6b5ad6b5ad6b5a)
  | 12 => ((((0x7f <<< 64) ||| 0xfffffef7bdef7bde) <<< 64) ||| 0xf7bdef7bdef7bdef)
  | 13 => ((((0x7b <<< 64) ||| 0xefbefb39ce739ce7) <<< 64) ||| 0x39ce739ce739ce73)
  | 14 => ((((0x7f <<< 64) ||| 0xffffffbdef7bdef7) <<< 64) ||| 0xbdef7bdef7bdef7b)
  | 15 => ((((0x7d <<< 64) ||| 0xf7df7dce739ce739) <<< 64) ||| 0xce739ce739ce739c)
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 1 => ((((0x7f <<< 64) ||| 0xfffffef7bdef7bde) <<< 64) ||| 0xf7bdef7bdef7bdef)
  | 2 => ((((0x79 <<< 64) ||| 0xe79e790842108421) <<< 64) ||| 0x842108421084210)
  | 3 => ((((0x7b <<< 64) ||| 0xefbefb39ce739ce7) <<< 64) ||| 0x39ce739ce739ce73)
  | 4 => ((((0x7f <<< 64) ||| 0xffffff7bdef7bdef) <<< 64) ||| 0x7bdef7bdef7bdef7)
  | 5 => ((((0x7d <<< 64) ||| 0xf7df7dce739ce739) <<< 64) ||| 0xce739ce739ce739c)
  | 6 => ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 7 => ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 8 => ((((0x7f <<< 64) ||| 0xffffffbdef7bdef7) <<< 64) ||| 0xbdef7bdef7bdef7b)
  | 9 => ((((0x7d <<< 64) ||| 0xf7df7dce739ce739) <<< 64) ||| 0xce739ce739ce739c)
  | 10 => ((((0x7f <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 2
  | 3 => 9
  | 4 => 30
  | 5 => 25
  | 6 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [12,18,35]
  | 1 => [15,17,18]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x49576270
  | 1 => 0x7769810b
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [12,19,35,41]
  | 1 => [7,12,35,41]
  | 2 => [10,14,26,34]
  | 3 => [15,17,19,41]
  | 4 => [10,12,29,41]
  | 5 => [15,20,32,41]
  | 6 => [15,19,35,41]
  | 7 => [10,15,29,31]
  | 8 => [10,12,35,41]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x7d2e003
  | 1 => 0x2b03dbf7
  | 2 => 0x2bedd088
  | 3 => 0x35e4fe9e
  | 4 => 0x3b0daa63
  | 5 => 0x4eb10048
  | 6 => 0x724db4b3
  | 7 => 0x805b26eb
  | 8 => 0xb7eab9b9
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [10,14,26,35,41]
  | 1 => [10,15,31,32,35]
  | 2 => [10,15,19,35,41]
  | 3 => [11,15,19,35,41]
  | 4 => [10,15,27,35,41]
  | 5 => [10,15,26,35,41]
  | 6 => [3,10,15,35,41]
  | 7 => [10,15,26,38,41]
  | 8 => [10,15,32,35,41]
  | 9 => [10,15,26,35,37]
  | 10 => [10,15,28,35,41]
  | 11 => [10,15,21,26,35]
  | 12 => [10,15,16,35,41]
  | 13 => [8,15,26,35,41]
  | 14 => [15,19,26,35,41]
  | 15 => [15,19,35,41]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [10,15,30,35,41]
  | 1 => [15,22,32,35,41]
  | 2 => [10,15,25,35,41]
  | 3 => [10,15,26,29,41]
  | 4 => [7,15,32,35,41]
  | 5 => [10,15,24,35,41]
  | 6 => [10,12,15,35,41]
  | 7 => [10,12,26,35,41]
  | 8 => [10,12,35,41]
  | 9 => [9,15,26,35,41]
  | 10 => [10,12,32,35,41]
  | 11 => [10,11,15,35,41]
  | 12 => [10,15,26,34,42]
  | 13 => [5,10,11,35,41]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x8669b7e
  | 1 => 0xa575fc5
  | 2 => 0x14cf25f7
  | 3 => 0x1718c76c
  | 4 => 0x1c990571
  | 5 => 0x1f16380d
  | 6 => 0x23aea368
  | 7 => 0x2e29f906
  | 8 => 0x2f84b7ed
  | 9 => 0x33337731
  | 10 => 0x3759a6f0
  | 11 => 0x3f47ba24
  | 12 => 0x466d415d
  | 13 => 0x5193853b
  | 14 => 0x6efe5e57
  | 15 => 0x724db4b3
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x79238a6e
  | 1 => 0x7b470aa6
  | 2 => 0xa09b4a5b
  | 3 => 0xa23928b7
  | 4 => 0xa29dda2b
  | 5 => 0xa4249164
  | 6 => 0xa494a127
  | 7 => 0xb49b635d
  | 8 => 0xb7eab9b9
  | 9 => 0xc2e94eae
  | 10 => 0xc509e33d
  | 11 => 0xc730a122
  | 12 => 0xce52c4fa
  | 13 => 0xdba040fd
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | _ => 0

def st_5_b0 : Nat → List Nat
  | 0 => [10,15,26,35,40,41]
  | 1 => [10,15,26,35,36,41]
  | 2 => [10,15,22,26,35,41]
  | 3 => [4,15,26,35,41]
  | 4 => [10,13,15,26,35,41]
  | 5 => [10,15,26,35,41]
  | 6 => [5,10,15,26,35,41]
  | 7 => [6,10,15,26,35,41]
  | 8 => [10,15,26,35,39,41]
  | 9 => [10,15,26,32,35,41]
  | 10 => [10,15,32,35,41]
  | 11 => [7,10,15,26,35,41]
  | 12 => [1,10,15,26,35,41]
  | 13 => [10,15,23,26,35,41]
  | 14 => [1,10,15,35,41]
  | 15 => [0,10,15,26,35,41]
  | _ => []
def st_5_b1 : Nat → List Nat
  | 0 => [2,10,15,26,35,41]
  | 1 => [2,10,26,35,41]
  | 2 => [10,15,26,33,35,41]
  | 3 => [10,15,26,35,41,42]
  | 4 => [0,10,15,26,35]
  | 5 => [4,10,15,26,35,41]
  | 6 => [10,11,15,26,35,41]
  | 7 => [10,11,15,35,41]
  | 8 => [10,15,26,34,35,41]
  | _ => []
def st_5 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_5_b0 (i % 16)
  | 1 => st_5_b1 (i % 16)
  | _ => []

def ht_5_b0 : Nat → Nat
  | 0 => 0x90d6eb4
  | 1 => 0x9e2bbbd
  | 2 => 0xd59fc0a
  | 3 => 0x14e17f6b
  | 4 => 0x1e29e5df
  | 5 => 0x1f16380d
  | 6 => 0x202fbf56
  | 7 => 0x21a8620b
  | 8 => 0x258c480e
  | 9 => 0x2c356191
  | 10 => 0x2f84b7ed
  | 11 => 0x34b0cb8f
  | 12 => 0x564c9356
  | 13 => 0x569c8b90
  | 14 => 0x599be9b2
  | 15 => 0x62f72036
  | _ => 0
def ht_5_b1 : Nat → Nat
  | 0 => 0x7f5dffb9
  | 1 => 0x92b4184b
  | 2 => 0x974979bd
  | 3 => 0xaacb8ff0
  | 4 => 0xb41bdfa3
  | 5 => 0xb762f0af
  | 6 => 0xc3e14ac6
  | 7 => 0xc730a122
  | 8 => 0xd5d7a2ce
  | _ => 0
def ht_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_5_b0 (i % 16)
  | 1 => ht_5_b1 (i % 16)
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [10,15,26,35,41]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0x1f16380d
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_0 == dom_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_0 goalM u ys) : RunD dom_x5_0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x5_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_0 roots_x5_0 goal_x5_0 7 := by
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
theorem low_x5_0 : Lower dom_x5_0 roots_x5_0 goal_x5_0 7 := S_x5_0.noCircuit

namespace S_x5_1
def pairsG : List (Nat × Nat) := [(32, 35), (32, 41), (32, 46), (32, 49), (32, 54), (33, 35), (33, 41), (33, 46), (33, 49), (33, 54), (34, 35), (34, 41), (34, 46), (34, 49), (34, 54), (36, 35), (36, 41), (36, 46), (36, 49), (36, 54), (37, 35), (37, 41), (37, 46), (37, 49), (37, 54), (38, 35), (38, 41), (38, 46), (38, 49), (38, 54), (40, 35), (40, 41), (40, 46), (40, 49), (40, 54), (42, 35), (42, 41), (42, 46), (42, 49), (42, 54), (44, 35), (44, 41), (44, 46), (44, 49), (44, 54), (48, 35), (48, 41), (48, 46), (48, 49), (48, 54), (50, 35), (50, 41), (50, 46), (50, 49), (50, 54), (52, 35), (52, 41), (52, 46), (52, 49), (52, 54), (56, 35), (56, 41), (56, 46), (56, 49), (56, 54), (58, 35), (58, 41), (58, 46), (58, 49), (58, 54), (60, 35), (60, 41), (60, 46), (60, 49), (60, 54), (37, 39), (37, 43), (37, 45), (37, 47), (37, 51), (37, 53), (37, 55), (37, 57), (37, 59), (37, 61), (37, 62), (37, 63), (38, 39), (38, 43), (38, 45), (38, 47), (38, 51), (38, 53), (38, 55), (38, 57), (38, 59), (38, 61), (38, 62), (38, 63), (58, 39), (58, 43), (58, 45), (58, 47), (58, 51), (58, 53), (58, 55), (58, 57), (58, 59), (58, 61), (58, 62), (58, 63), (60, 39), (60, 43), (60, 45), (60, 47), (60, 51), (60, 53), (60, 55), (60, 57), (60, 59), (60, 61), (60, 62), (60, 63), (42, 43), (44, 45), (50, 51), (52, 53), (56, 57)]
def r1sG : List Nat := [32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 42, 44, 50, 52, 56]
def r2sG : List Nat := [35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 62, 63, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 62, 63, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 62, 63, 39, 43, 45, 47, 51, 53, 55, 57, 59, 61, 62, 63, 43, 45, 51, 53, 57]
def mpG : Nat := ((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x5_1.map (· &&& dom_x5_1)
def goalM : Nat := goal_x5_1 &&& dom_x5_1
def wireAt : Nat → Nat
  | 0 => 0xaaaaaaaa00000000
  | 1 => 0xc0c0c0c000000000
  | 2 => 0xc8c8c8c800000000
  | 3 => 0xcccccccc00000000
  | 4 => 0xf0f0f00000000000
  | 5 => 0xf0f0f0f000000000
  | 6 => 0xfafafa0000000000
  | 7 => 0xfafafafa00000000
  | 8 => 0xff00ff0000000000
  | 9 => 0xffff000000000000
  | 10 => 0xffffff0000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => ((0x7ff800 <<< 64) ||| 0x1f003e0)
  | 1 => ((0x7ff800000 <<< 64) ||| 0x3e000000)
  | 2 => ((0x7ff800000 <<< 64) ||| 0x3e000000)
  | 3 => ((0x28007fffff80003e <<< 64) ||| 0x7c00f83e007c00)
  | 4 => ((0x57ff8000000007c0 <<< 64) ||| 0xf801f0000000000)
  | 5 => ((0x57ff8007ffffffc0 <<< 64) ||| 0xf801f003fff8000)
  | 6 => ((0x57ff8000000007c0 <<< 64) ||| 0xf801f0000000000)
  | 7 => ((0x57ff8007ffffffc0 <<< 64) ||| 0xf801f003fff83e0)
  | 8 => ((0x9ffffff8000007ff <<< 64) ||| 0xf0001fffc0000000)
  | 9 => ((0xe7fffff8000007ff <<< 64) ||| 0xffffe00000000000)
  | 10 => ((0xfffffff8000007ff <<< 64) ||| 0xffffffffc0000000)
  | _ => 0

def p2At : Nat → Nat
  | 0 => ((0xfdffdffdffdffad6 <<< 64) ||| 0xb5ad6b5ad6b5ad6b)
  | 1 => ((0x624e24e24e24d29 <<< 64) ||| 0x4a5294a5294a5294)
  | 2 => ((0x2eadeadeadeadd6b <<< 64) ||| 0x5ad6b5ad6b5ad6b5)
  | 3 => ((0x2eadeadeadeadd6b <<< 64) ||| 0x5ad6b5ad6b5ad6b5)
  | 4 => ((0x5736736736736529 <<< 64) ||| 0x4a5294a5294a5294)
  | 5 => ((0x5736f36f36f36d29 <<< 64) ||| 0x4a5294a5294a5294)
  | 6 => ((0xffff7ff7ff7ff7bd <<< 64) ||| 0xef7bdef7bdef7bde)
  | 7 => ((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff)
  | 8 => ((0x9fc77c77c77c718c <<< 64) ||| 0x6318c6318c6318c6)
  | 9 => ((0xe7f87f87f87f8631 <<< 64) ||| 0x8c6318c6318c6318)
  | 10 => ((0xffff7ff7ff7ff7bd <<< 64) ||| 0xef7bdef7bdef7bde)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,2,10]
  | 1 => [0,3,6]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x9f3c6b6
  | 1 => 0x9ec68466
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,2,8,9]
  | 1 => [0,1,3,10]
  | 2 => [0,3,7,10]
  | 3 => [0,3,5,10]
  | 4 => [0,3,4,10]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x24f5c5d7
  | 1 => 0x7efd53aa
  | 2 => 0x8bcff7a0
  | 3 => 0xa335fb0e
  | 4 => 0xde3440a1
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,3,5,8,10]
  | 1 => [0,1,3,8,9]
  | 2 => [0,3,5,10]
  | 3 => [0,3,7,8,9]
  | 4 => [0,3,5,8,9]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0xae81eb
  | 1 => 0x99ff52cb
  | 2 => 0xa335fb0e
  | 3 => 0xa6d1f6c1
  | 4 => 0xbe37fa2f
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [0,3,5,8,9]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0xbe37fa2f
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_1 == dom_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_1 goalM u ys) : RunD dom_x5_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x5_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_1 roots_x5_1 goal_x5_1 6 := by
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
theorem low_x5_1 : Lower dom_x5_1 roots_x5_1 goal_x5_1 6 := S_x5_1.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 11), (0, 14), (0, 19), (0, 22), (0, 25), (0, 35), (0, 41), (0, 49), (1, 11), (1, 14), (1, 19), (1, 22), (1, 25), (1, 35), (1, 41), (1, 49), (2, 11), (2, 14), (2, 19), (2, 22), (2, 25), (2, 35), (2, 41), (2, 49), (3, 11), (3, 14), (3, 19), (3, 22), (3, 25), (3, 35), (3, 41), (3, 49), (4, 11), (4, 14), (4, 19), (4, 22), (4, 25), (4, 35), (4, 41), (4, 49), (5, 11), (5, 14), (5, 19), (5, 22), (5, 25), (5, 35), (5, 41), (5, 49), (6, 11), (6, 14), (6, 19), (6, 22), (6, 25), (6, 35), (6, 41), (6, 49), (7, 11), (7, 14), (7, 19), (7, 22), (7, 25), (7, 35), (7, 41), (7, 49), (8, 11), (8, 14), (8, 19), (8, 22), (8, 25), (8, 35), (8, 41), (8, 49), (9, 11), (9, 14), (9, 19), (9, 22), (9, 25), (9, 35), (9, 41), (9, 49), (10, 11), (10, 14), (10, 19), (10, 22), (10, 25), (10, 35), (10, 41), (10, 49), (12, 11), (12, 14), (12, 19), (12, 22), (12, 25), (12, 35), (12, 41), (12, 49), (13, 11), (13, 14), (13, 19), (13, 22), (13, 25), (13, 35), (13, 41), (13, 49), (16, 11), (16, 14), (16, 19), (16, 22), (16, 25), (16, 35), (16, 41), (16, 49), (17, 11), (17, 14), (17, 19), (17, 22), (17, 25), (17, 35), (17, 41), (17, 49), (18, 11), (18, 14), (18, 19), (18, 22), (18, 25), (18, 35), (18, 41), (18, 49), (20, 11), (20, 14), (20, 19), (20, 22), (20, 25), (20, 35), (20, 41), (20, 49), (21, 11), (21, 14), (21, 19), (21, 22), (21, 25), (21, 35), (21, 41), (21, 49), (24, 11), (24, 14), (24, 19), (24, 22), (24, 25), (24, 35), (24, 41), (24, 49), (26, 11), (26, 14), (26, 19), (26, 22), (26, 25), (26, 35), (26, 41), (26, 49), (28, 11), (28, 14), (28, 19), (28, 22), (28, 25), (28, 35), (28, 41), (28, 49), (32, 11), (32, 14), (32, 19), (32, 22), (32, 25), (32, 35), (32, 41), (32, 49), (33, 11), (33, 14), (33, 19), (33, 22), (33, 25), (33, 35), (33, 41), (33, 49), (34, 11), (34, 14), (34, 19), (34, 22), (34, 25), (34, 35), (34, 41), (34, 49), (36, 11), (36, 14), (36, 19), (36, 22), (36, 25), (36, 35), (36, 41), (36, 49), (37, 11), (37, 14), (37, 19), (37, 22), (37, 25), (37, 35), (37, 41), (37, 49), (38, 11), (38, 14), (38, 19), (38, 22), (38, 25), (38, 35), (38, 41), (38, 49), (40, 11), (40, 14), (40, 19), (40, 22), (40, 25), (40, 35), (40, 41), (40, 49), (42, 11), (42, 14), (42, 19), (42, 22), (42, 25), (42, 35), (42, 41), (42, 49), (44, 11), (44, 14), (44, 19), (44, 22), (44, 25), (44, 35), (44, 41), (44, 49), (48, 11), (48, 14), (48, 19), (48, 22), (48, 25), (48, 35), (48, 41), (48, 49), (50, 11), (50, 14), (50, 19), (50, 22), (50, 25), (50, 35), (50, 41), (50, 49), (52, 11), (52, 14), (52, 19), (52, 22), (52, 25), (52, 35), (52, 41), (52, 49), (56, 11), (56, 14), (56, 19), (56, 22), (56, 25), (56, 35), (56, 41), (56, 49), (58, 11), (58, 14), (58, 19), (58, 22), (58, 25), (58, 35), (58, 41), (58, 49), (60, 11), (60, 14), (60, 19), (60, 22), (60, 25), (60, 35), (60, 41), (60, 49), (7, 15), (7, 23), (7, 39), (13, 15), (13, 29), (13, 45), (21, 23), (21, 29), (21, 53), (26, 27), (26, 30), (28, 29), (28, 30), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (42, 43), (42, 46), (44, 45), (44, 46), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 40, 40, 40, 40, 40, 40, 40, 40, 42, 42, 42, 42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60, 7, 7, 7, 13, 13, 13, 21, 21, 21, 26, 26, 28, 28, 37, 37, 37, 38, 38, 38, 42, 42, 44, 44, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 11, 14, 19, 22, 25, 35, 41, 49, 15, 23, 39, 15, 29, 45, 23, 29, 53, 27, 30, 29, 30, 39, 45, 53, 39, 46, 54, 43, 46, 45, 46, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def wireAt_b0 : Nat → Nat
  | 0 => 0xaaaaaaaa
  | 1 => 0xffffffff
  | 2 => 0xff000000ff
  | 3 => 0x333300003333
  | 4 => 0xeeee0000eeee
  | 5 => 0xffff0000ffff
  | 6 => 0x33003300330033
  | 7 => 0x55005500550055
  | 8 => 0xff00ff00ff00ff
  | 9 => 0x1111111111111111
  | 10 => 0x2222222222222222
  | 11 => 0x3333333333333333
  | 12 => 0x3333333333ff33ff
  | 13 => 0x3333333377777777
  | 14 => 0x333333ff333333ff
  | 15 => 0x3333777733337777
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x5544554455445544
  | 2 => 0x5555550055555500
  | 3 => 0x5555555544444444
  | 4 => 0x5555555555005500
  | 5 => 0x5555555555555555
  | 6 => 0x555555555555ffff
  | 7 => 0x5555555577777777
  | 8 => 0x555555ff555555ff
  | 9 => 0x5555777755557777
  | 10 => 0x7777777777777777
  | 11 => 0x8888880088888800
  | 12 => 0x8888888888880000
  | 13 => 0x8888888888888888
  | 14 => 0xaa22aa22aa22aa22
  | 15 => 0xaa88aa88aa88aa88
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xaaaa8888aaaa8888
  | 1 => 0xaaaaaa00aaaaaa00
  | 2 => 0xaaaaaa8800000000
  | 3 => 0xaaaaaa88aaaaaa88
  | 4 => 0xaaaaaaaa00000000
  | 5 => 0xaaaaaaaa88888888
  | 6 => 0xaaaaaaaaaa00aa00
  | 7 => 0xaaaaaaaaaaaa0000
  | 8 => 0xaaaaaaaaaaaaaaaa
  | 9 => 0xaaaaaaffaaaaaaff
  | 10 => 0xaaaabbbbaaaabbbb
  | 11 => 0xaabbaabbaabbaabb
  | 12 => 0xbbbbbbbb00000000
  | 13 => 0xbbbbbbbb11111111
  | 14 => 0xbbbbbbbbbbbbbbbb
  | 15 => 0xcc44cc44cc44cc44
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xcc88cc88cc88cc88
  | 1 => 0xcccc8888cccc8888
  | 2 => 0xcccccc00cccccc00
  | 3 => 0xcccccc88cccccc88
  | 4 => 0xcccccccc88888888
  | 5 => 0xcccccccccc00cc00
  | 6 => 0xcccccccccccccccc
  | 7 => 0xdddddddddddddddd
  | 8 => 0xee00ee00ee00ee00
  | 9 => 0xeeee0000eeee0000
  | 10 => 0xeeeeee00eeeeee00
  | 11 => 0xeeeeeeaacccccc00
  | 12 => 0xeeeeeeaaeeeeeeaa
  | 13 => 0xeeeeeeee00000000
  | 14 => 0xeeeeeeee44444444
  | 15 => 0xeeeeeeeeee00ee00
  | _ => 0
def wireAt_b4 : Nat → Nat
  | 0 => 0xeeeeeeeeeeaaeeaa
  | 1 => 0xeeeeeeeeeeeeeeee
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xff11ff11ff11ff11
  | 5 => 0xff33ff33ff33ff33
  | 6 => 0xff55ff55ff55ff55
  | 7 => 0xff88ff88ff88ff88
  | 8 => 0xffaacc88ffaacc88
  | 9 => 0xffaaffaa00000000
  | 10 => 0xffaaffaacc88cc88
  | 11 => 0xffaaffaaffaa0000
  | 12 => 0xffaaffaaffaaffaa
  | 13 => 0xffccffccaa88aa88
  | 14 => 0xffccffccffcc0000
  | 15 => 0xffccffccffccffcc
  | _ => 0
def wireAt_b5 : Nat → Nat
  | 0 => 0xffeeffeeffeeffee
  | 1 => 0xffff0000ffff0000
  | 2 => 0xffff1111ffff1111
  | 3 => 0xffff3333ffff3333
  | 4 => 0xffff5555ffff5555
  | 5 => 0xffffaaaa00000000
  | 6 => 0xffffaaaaffffaaaa
  | 7 => 0xffffccccffffcccc
  | 8 => 0xffffeeeeffffeeee
  | 9 => 0xffffff00aaaaaa00
  | 10 => 0xffffff00cccccc00
  | 11 => 0xffffff00ffffff00
  | 12 => 0xffffffaaffffffaa
  | 13 => 0xffffffccffffffcc
  | 14 => 0xffffffff00000000
  | 15 => 0xffffffff33333333
  | _ => 0
def wireAt_b6 : Nat → Nat
  | 0 => 0xffffffff44444444
  | 1 => 0xffffffff55555555
  | 2 => 0xffffffff88888888
  | 3 => 0xffffffffaaaaaaaa
  | 4 => 0xffffffffcccccc00
  | 5 => 0xffffffffcccccccc
  | 6 => 0xffffffffff00ff00
  | 7 => 0xffffffffffff0000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | 4 => wireAt_b4 (i % 16)
  | 5 => wireAt_b5 (i % 16)
  | 6 => wireAt_b6 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => ((((((((0x1ff00000000 <<< 64) ||| 0) <<< 64) ||| 0xff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xff00ff00ff00ff00)
  | 1 => ((((((((0x1fff00000000 <<< 64) ||| 0) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 2 => ((((((((0x7e00700000000 <<< 64) ||| 0xffffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0) <<< 64) ||| 0xffffffffffffffff)
  | 3 => ((((((((0x60e03800000000 <<< 64) ||| 0xff00ff00ffff) <<< 64) ||| 0xffff0000000000) <<< 64) ||| 0xffff00ffff) <<< 64) ||| 0xffff0000ffff)
  | 4 => ((((((((0x1fe03f00000000 <<< 64) ||| 0xff00ffff00) <<< 64) ||| 0xffff000000000000) <<< 64) ||| 0xff00ffff00) <<< 64) ||| 0xffffff00ffffff00)
  | 5 => ((((((((0x7fe03f00000000 <<< 64) ||| 0xffffffffffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 6 => ((((((((0x600e1c0000000ff <<< 64) ||| 0xff00000000ffff) <<< 64) ||| 0xffff000000ffff) <<< 64) ||| 0xffff0000000000) <<< 64) ||| 0xffff0000ffff)
  | 7 => ((((((((0x7870000000000ff <<< 64) ||| 0xffff000000ff00ff) <<< 64) ||| 0xff00ff00000000ff) <<< 64) ||| 0xff00ff0000000000) <<< 64) ||| 0xff00ff00ff00ff)
  | 8 => ((((((((0x787e1c7000000ff <<< 64) ||| 0xffff000000ffffff) <<< 64) ||| 0xffffff000000ffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0xffffffffffffffff)
  | 9 => ((((((((0xce601800ff00ffff <<< 64) ||| 0xffff00ff0000ff) <<< 64) ||| 0xffff00ff00ff) <<< 64) ||| 0xff00ff0000ff) <<< 64) ||| 0xff000000ff)
  | 10 => ((((((((0xe1f800000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff00000000ff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xff000000ff00)
  | 11 => ((((((((0xce60f9f8ff00ffff <<< 64) ||| 0xffff00ff00ffff) <<< 64) ||| 0xffffff00ffffff) <<< 64) ||| 0xffffffff00ffff) <<< 64) ||| 0xffff0000ffff)
  | 12 => ((((((((0xce60f9ffff00ffff <<< 64) ||| 0xffff00ff00ffff) <<< 64) ||| 0xffffff00ffffff) <<< 64) ||| 0xffffffffff00ffff) <<< 64) ||| 0xffffffffffffffff)
  | 13 => ((((((((0xce60fff8ff00ffff <<< 64) ||| 0xffff00ff00ffff) <<< 64) ||| 0xffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff00ffffff)
  | 14 => ((((((((0xce67f9ffff00ffff <<< 64) ||| 0xffff00ffffffff) <<< 64) ||| 0xffffffff00ffffff) <<< 64) ||| 0xffffffff00ffff) <<< 64) ||| 0xffffffffffffffff)
  | 15 => ((((((((0xce7ff9f8ff00ffff <<< 64) ||| 0xffffffffffffff) <<< 64) ||| 0xffffffff00ffffff) <<< 64) ||| 0xffffffffffffff) <<< 64) ||| 0xffffff00ffffff)
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => ((((((((0x319f060000ff0000 <<< 64) ||| 0xff0000ff00ff0000) <<< 64) ||| 0xff000000ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xff000000ff0000)
  | 1 => ((((((((0xf9ff1e00ffffff00 <<< 64) ||| 0xff00ffffffff0000) <<< 64) ||| 0xff0000ffffff0000) <<< 64) ||| 0xff000000ffff00ff) <<< 64) ||| 0xff000000ff0000)
  | 2 => ((((((((0xfff81e00ffffffff <<< 64) ||| 0xffffffffff000000) <<< 64) ||| 0xffffff00ff) <<< 64) ||| 0xff00ff00ffff00ff) <<< 64) ||| 0)
  | 3 => ((((((((0xffff0600ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ff00ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xff000000ff0000)
  | 4 => ((((((((0xffff1e00ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffff0000) <<< 64) ||| 0xffff00ff) <<< 64) ||| 0)
  | 5 => ((((((((0xffff1e00ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffff00ff) <<< 64) ||| 0xff00ff00ffff00ff) <<< 64) ||| 0xff00ff00ff00ff)
  | 6 => ((((((((0xffff1e3fffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffff00ff) <<< 64) ||| 0xff00ffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 7 => ((((((((0xffff1ff8ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff00ffffff)
  | 8 => ((((((((0xfffffe07ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ff00ffff00ff) <<< 64) ||| 0xffffffffffffffff)
  | 9 => ((((((((0xfffffe38ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffffffff) <<< 64) ||| 0xffffff00ffffff)
  | 10 => ((((((((0xfffffff8ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff00ffffff)
  | 11 => 0
  | 12 => 0
  | 13 => ((((((((0x700000000 <<< 64) ||| 0) <<< 64) ||| 0) <<< 64) ||| 0) <<< 64) ||| 0xff000000ff000000)
  | 14 => ((((((((0xe1f800000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff00000000ff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xff000000ff00)
  | 15 => ((((((((0x3f00000000 <<< 64) ||| 0) <<< 64) ||| 0) <<< 64) ||| 0xff0000ff00) <<< 64) ||| 0xff000000ff000000)
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => ((((((((0x1c700000000 <<< 64) ||| 0) <<< 64) ||| 0xff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0xff000000ff000000)
  | 1 => ((((((((0x1f800000000 <<< 64) ||| 0) <<< 64) ||| 0xff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0)
  | 2 => 0
  | 3 => ((((((((0x1ff00000000 <<< 64) ||| 0) <<< 64) ||| 0xff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xff000000ff000000)
  | 4 => ((((((((0xe00000000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0) <<< 64) ||| 0)
  | 5 => ((((((((0xe00700000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0) <<< 64) ||| 0xff000000ff000000)
  | 6 => ((((((((0xe03800000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0xff0000ff00) <<< 64) ||| 0)
  | 7 => ((((((((0xe1c000000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff00000000ff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0)
  | 8 => ((((((((0xe1ff00000000 <<< 64) ||| 0xff00) <<< 64) ||| 0xff00000000ff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xff00ff00ff00ff00)
  | 9 => ((((((((0x7e1ff00000000 <<< 64) ||| 0xffffff) <<< 64) ||| 0xffffff000000ff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xffffffffffffffff)
  | 10 => ((((((((0x60e1ff00000000 <<< 64) ||| 0xff00ff00ffff) <<< 64) ||| 0xffff000000ff00) <<< 64) ||| 0xff00ffff00ffff) <<< 64) ||| 0xff00ffffff00ffff)
  | 11 => ((((((((0x600e1ff000000ff <<< 64) ||| 0xff00000000ffff) <<< 64) ||| 0xffff000000ffff) <<< 64) ||| 0xffffff0000ff00) <<< 64) ||| 0xff00ffffff00ffff)
  | 12 => ((((((((0xce60e000ff00ffff <<< 64) ||| 0xffff00ff00ffff) <<< 64) ||| 0xffff0000000000) <<< 64) ||| 0) <<< 64) ||| 0)
  | 13 => ((((((((0xce60f800ff00ffff <<< 64) ||| 0xffff00ff00ffff) <<< 64) ||| 0xffffff00ff00ff) <<< 64) ||| 0xff00ff0000ff) <<< 64) ||| 0xff000000ff)
  | 14 => ((((((((0xce60f9ffff00ffff <<< 64) ||| 0xffff00ff00ffff) <<< 64) ||| 0xffffff00ffffff) <<< 64) ||| 0xffffffff00ffff) <<< 64) ||| 0xff00ffffff00ffff)
  | 15 => ((((((((0x319f060000ff0000 <<< 64) ||| 0xff0000ff00ff0000) <<< 64) ||| 0xff000000ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xff000000ff0000)
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => ((((((((0x3018060700ff0000 <<< 64) ||| 0xff00000000) <<< 64) ||| 0xff000000) <<< 64) ||| 0xff0000) <<< 64) ||| 0xff000000ff000000)
  | 1 => ((((((((0x3180060700ff0000 <<< 64) ||| 0xff00000000000000) <<< 64) ||| 0xff000000) <<< 64) ||| 0xff00000000000000) <<< 64) ||| 0xff000000ff000000)
  | 2 => ((((((((0x3198060000ff0000 <<< 64) ||| 0xff0000ff00000000) <<< 64) ||| 0xff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0)
  | 3 => ((((((((0x3198060700ff0000 <<< 64) ||| 0xff0000ff00000000) <<< 64) ||| 0xff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xff000000ff000000)
  | 4 => ((((((((0x319f000700ff0000 <<< 64) ||| 0xff0000ff00ff0000) <<< 64) ||| 0xff00000000000000) <<< 64) ||| 0) <<< 64) ||| 0xff000000ff000000)
  | 5 => ((((((((0x319f060000ff0000 <<< 64) ||| 0xff0000ff00ff0000) <<< 64) ||| 0xff000000ff000000) <<< 64) ||| 0xff0000) <<< 64) ||| 0)
  | 6 => ((((((((0x319f060700ff0000 <<< 64) ||| 0xff0000ff00ff0000) <<< 64) ||| 0xff000000ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xffff0000ffff0000)
  | 7 => ((((((((0xffff1e07ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffff00ff) <<< 64) ||| 0xff00ff00ffff00ff) <<< 64) ||| 0xffff00ffffff00ff)
  | 8 => ((((((((0x3018063800ff0000 <<< 64) ||| 0xff00000000) <<< 64) ||| 0xff000000) <<< 64) ||| 0xff00ffff00) <<< 64) ||| 0)
  | 9 => ((((((((0x318007c000ff0000 <<< 64) ||| 0xff00000000000000) <<< 64) ||| 0xff00ff00) <<< 64) ||| 0xffff000000000000) <<< 64) ||| 0)
  | 10 => ((((((((0x319807f800ff0000 <<< 64) ||| 0xff0000ff00000000) <<< 64) ||| 0xff00ff00) <<< 64) ||| 0xffff00ff00ffff00) <<< 64) ||| 0)
  | 11 => ((((((((0x3198e60000ff0000 <<< 64) ||| 0xff0000ff0000ff00) <<< 64) ||| 0xff0000ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0)
  | 12 => ((((((((0x3198e7ff00ff0000 <<< 64) ||| 0xff0000ff0000ff00) <<< 64) ||| 0xff0000ff00ff00) <<< 64) ||| 0xffff00ff00ffff00) <<< 64) ||| 0xff00ff00ff00ff00)
  | 13 => ((((((((0x319fe00000ff0000 <<< 64) ||| 0xff0000ff00ffff00) <<< 64) ||| 0xffff000000000000) <<< 64) ||| 0) <<< 64) ||| 0)
  | 14 => ((((((((0x319fe60000ff0000 <<< 64) ||| 0xff0000ff00ffff00) <<< 64) ||| 0xffff0000ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xff000000ff0000)
  | 15 => ((((((((0x319fe63800ff0000 <<< 64) ||| 0xff0000ff00ffff00) <<< 64) ||| 0xffff0000ff000000) <<< 64) ||| 0xff00ffff00) <<< 64) ||| 0)
  | _ => 0
def p1At_b4 : Nat → Nat
  | 0 => ((((((((0x319fe7ff00ff0000 <<< 64) ||| 0xff0000ff00ffff00) <<< 64) ||| 0xffff0000ff00ff00) <<< 64) ||| 0xff00ff00ffff00) <<< 64) ||| 0xff00ff00ff00ff00)
  | 1 => ((((((((0x319fe7ff00ff0000 <<< 64) ||| 0xff0000ff00ffff00) <<< 64) ||| 0xffff0000ff00ff00) <<< 64) ||| 0xffff00ff00ffff00) <<< 64) ||| 0xffffff00ffffff00)
  | 2 => ((((((((0xc667f9ffff0000ff <<< 64) ||| 0xff0000ffffff) <<< 64) ||| 0xff0000ffff) <<< 64) ||| 0xffff000000) <<< 64) ||| 0xffffffff00000000)
  | 3 => ((((((((0xf8781e38ffffff00 <<< 64) ||| 0xffffff000000) <<< 64) ||| 0xffffff0000) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0)
  | 4 => ((((((((0xfe781e38ffffffff <<< 64) ||| 0xffffffff0000ff) <<< 64) ||| 0xffffffff00ff) <<< 64) ||| 0xffffffffffff) <<< 64) ||| 0xff000000ff)
  | 5 => ((((((((0xfe78fff8ffffffff <<< 64) ||| 0xffffffff00ffff) <<< 64) ||| 0xffffffffffffff) <<< 64) ||| 0xffffffffffffff) <<< 64) ||| 0xffff0000ffff)
  | 6 => ((((((((0xffff1e38ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffff00ff) <<< 64) ||| 0xff00ffffffffffff) <<< 64) ||| 0xff00ff00ff00ff)
  | 7 => ((((((((0xf8781e3fffffff00 <<< 64) ||| 0xffffff000000) <<< 64) ||| 0xffffff0000) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0xff000000ff000000)
  | 8 => ((((((((0xf8181fc7ffffff00 <<< 64) ||| 0xff00000000) <<< 64) ||| 0xffffffff00) <<< 64) ||| 0xff000000ff0000) <<< 64) ||| 0xff000000ff000000)
  | 9 => ((((((((0xf878e000ffffff00 <<< 64) ||| 0xffffff00ff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0) <<< 64) ||| 0)
  | 10 => ((((((((0xf878e607ffffff00 <<< 64) ||| 0xffffff00ff00) <<< 64) ||| 0xff0000ff000000) <<< 64) ||| 0xff0000) <<< 64) ||| 0xff000000ff000000)
  | 11 => ((((((((0xf878ffc0ffffff00 <<< 64) ||| 0xffffff00ff00) <<< 64) ||| 0xff00ffffffff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0)
  | 12 => ((((((((0xf878ffffffffff00 <<< 64) ||| 0xffffff00ff00) <<< 64) ||| 0xff00ffffffff00) <<< 64) ||| 0xff00ffffffffff) <<< 64) ||| 0xff00ff00ff00ff00)
  | 13 => ((((((((0xf9ff003fffffff00 <<< 64) ||| 0xff00ffffffff0000) <<< 64) ||| 0xff00000000000000) <<< 64) ||| 0xff0000ff00) <<< 64) ||| 0xff000000ff000000)
  | 14 => ((((((((0xf9ff1e00ffffff00 <<< 64) ||| 0xff00ffffffff0000) <<< 64) ||| 0xff0000ffffff0000) <<< 64) ||| 0xff00000000000000) <<< 64) ||| 0)
  | 15 => ((((((((0xf9ff1e3fffffff00 <<< 64) ||| 0xff00ffffffff0000) <<< 64) ||| 0xff0000ffffff0000) <<< 64) ||| 0xff0000ffffffffff) <<< 64) ||| 0xffff0000ffff0000)
  | _ => 0
def p1At_b5 : Nat → Nat
  | 0 => ((((((((0xf9ffffffffffff00 <<< 64) ||| 0xff00ffffffffff00) <<< 64) ||| 0xffff00ffffffff00) <<< 64) ||| 0xffff00ffffffffff) <<< 64) ||| 0xffffff00ffffff00)
  | 1 => ((((((((0xff801fc0ffffffff <<< 64) ||| 0xffff000000000000) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0)
  | 2 => ((((((((0xffe01fc0ffffffff <<< 64) ||| 0xffffff00ff0000ff) <<< 64) ||| 0xffffffffffff) <<< 64) ||| 0xffffff00ff0000ff) <<< 64) ||| 0xff000000ff)
  | 3 => ((((((((0xffe0fff8ffffffff <<< 64) ||| 0xffffff00ff00ffff) <<< 64) ||| 0xffffffffffffff) <<< 64) ||| 0xffffffffff00ffff) <<< 64) ||| 0xffff0000ffff)
  | 4 => ((((((((0xffff1fc0ffffffff <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ffffffffffff) <<< 64) ||| 0xffffff00ffff00ff) <<< 64) ||| 0xff00ff00ff00ff)
  | 5 => ((((((((0xff80e000ffffffff <<< 64) ||| 0xffff00000000ff00) <<< 64) ||| 0xff000000000000) <<< 64) ||| 0) <<< 64) ||| 0)
  | 6 => ((((((((0xff80ffffffffffff <<< 64) ||| 0xffff00000000ff00) <<< 64) ||| 0xff00ffffffffff) <<< 64) ||| 0xffffffff0000ff00) <<< 64) ||| 0xff00ff00ff00ff00)
  | 7 => ((((((((0xff9f1fc7ffffffff <<< 64) ||| 0xffff00ff00ff0000) <<< 64) ||| 0xff0000ffffffffff) <<< 64) ||| 0xffffff0000ff0000) <<< 64) ||| 0xffff0000ffff0000)
  | 8 => ((((((((0xff9fffffffffffff <<< 64) ||| 0xffff00ff00ffff00) <<< 64) ||| 0xffff00ffffffffff) <<< 64) ||| 0xffffffff00ffff00) <<< 64) ||| 0xffffff00ffffff00)
  | 9 => ((((((((0xfff801f8ffffffff <<< 64) ||| 0xffffffffff000000) <<< 64) ||| 0xff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0)
  | 10 => ((((((((0xfff80600ffffffff <<< 64) ||| 0xffffffffff000000) <<< 64) ||| 0xff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0)
  | 11 => ((((((((0xfff81ff8ffffffff <<< 64) ||| 0xffffffffff000000) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0)
  | 12 => ((((((((0xfff8ffffffffffff <<< 64) ||| 0xffffffffff00ff00) <<< 64) ||| 0xff00ffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xff00ff00ff00ff00)
  | 13 => ((((((((0xffff1fffffffffff <<< 64) ||| 0xffffffffffff0000) <<< 64) ||| 0xff0000ffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffff0000ffff0000)
  | 14 => ((((((((0xffffe000ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0) <<< 64) ||| 0)
  | 15 => ((((((((0xfffff9f8ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffff00ffffff) <<< 64) ||| 0xffffffff00ffff) <<< 64) ||| 0xffff0000ffff)
  | _ => 0
def p1At_b6 : Nat → Nat
  | 0 => ((((((((0xffffe600ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff00ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xff000000ff0000)
  | 1 => ((((((((0xfffffe00ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffff00ff) <<< 64) ||| 0xff00ff00ffff00ff) <<< 64) ||| 0xff00ff00ff00ff)
  | 2 => ((((((((0xffffe007ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0) <<< 64) ||| 0xff000000ff000000)
  | 3 => ((((((((0xffffe1ffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff000000ff00) <<< 64) ||| 0xff00ff0000ff00) <<< 64) ||| 0xff00ff00ff00ff00)
  | 4 => ((((((((0xffffe600ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff00ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0)
  | 5 => ((((((((0xffffe607ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff00ff000000) <<< 64) ||| 0xff00000000ff0000) <<< 64) ||| 0xffff0000ffff0000)
  | 6 => ((((((((0xfffffe38ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffff0000) <<< 64) ||| 0xffffffffff) <<< 64) ||| 0)
  | 7 => ((((((((0xffffffc0ffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffff0000000000) <<< 64) ||| 0)
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | 4 => p1At_b4 (i % 16)
  | 5 => p1At_b5 (i % 16)
  | 6 => p1At_b6 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => ((((((((0xadb15151515 <<< 64) ||| 0x1515151515151515) <<< 64) ||| 0x1515151515151515) <<< 64) ||| 0x1515151515151515) <<< 64) ||| 0x1515151515151515)
  | 1 => ((((((((0x1edb1f1f1f1f <<< 64) ||| 0x1f1f1f1f1f1f1f1f) <<< 64) ||| 0x1f1f1f1f1f1f1f1f) <<< 64) ||| 0x1f1f1f1f1f1f1f1f) <<< 64) ||| 0x1f1f1f1f1f1f1f1f)
  | 2 => ((((((((0x1200420202020 <<< 64) ||| 0x2020202020202020) <<< 64) ||| 0x2020202020202020) <<< 64) ||| 0x2020202020202020) <<< 64) ||| 0x2020202020202020)
  | 3 => ((((((((0x20402040404040 <<< 64) ||| 0x4040404040404040) <<< 64) ||| 0x4040404040404040) <<< 64) ||| 0x4040404040404040) <<< 64) ||| 0x4040404040404040)
  | 4 => ((((((((0x7b602d63636363 <<< 64) ||| 0x6363636363636363) <<< 64) ||| 0x6363636363636363) <<< 64) ||| 0x6363636363636363) <<< 64) ||| 0x6363636363636363)
  | 5 => ((((((((0x7b602d63636363 <<< 64) ||| 0x6363636363636363) <<< 64) ||| 0x6363636363636363) <<< 64) ||| 0x6363636363636363) <<< 64) ||| 0x6363636363636363)
  | 6 => ((((((((0x200810080808080 <<< 64) ||| 0x8080808080808080) <<< 64) ||| 0x8080808080808080) <<< 64) ||| 0x8080808080808080) <<< 64) ||| 0x8080808080808080)
  | 7 => ((((((((0x504000008080808 <<< 64) ||| 0x808080808080808) <<< 64) ||| 0x808080808080808) <<< 64) ||| 0x808080808080808) <<< 64) ||| 0x808080808080808)
  | 8 => ((((((((0x785a146acacacac <<< 64) ||| 0xacacacacacacacac) <<< 64) ||| 0xacacacacacacacac) <<< 64) ||| 0xacacacacacacacac) <<< 64) ||| 0xacacacacacacacac)
  | 9 => 0
  | 10 => ((((((((0x4a20c9b0d0d0d0d0 <<< 64) ||| 0xd0d0d0d0d0d0d0d0) <<< 64) ||| 0xd0d0d0d0d0d0d0d0) <<< 64) ||| 0xd0d0d0d0d0d0d0d0) <<< 64) ||| 0xd0d0d0d0d0d0d0d0)
  | 11 => ((((((((0x4a20c9b0d0d0d0d0 <<< 64) ||| 0xd0d0d0d0d0d0d0d0) <<< 64) ||| 0xd0d0d0d0d0d0d0d0) <<< 64) ||| 0xd0d0d0d0d0d0d0d0) <<< 64) ||| 0xd0d0d0d0d0d0d0d0)
  | 12 => ((((((((0x4a20c9f2dcdcdcdc <<< 64) ||| 0xdcdcdcdcdcdcdcdc) <<< 64) ||| 0xdcdcdcdcdcdcdcdc) <<< 64) ||| 0xdcdcdcdcdcdcdcdc) <<< 64) ||| 0xdcdcdcdcdcdcdcdc)
  | 13 => ((((((((0x4a20ddb0dadadada <<< 64) ||| 0xdadadadadadadada) <<< 64) ||| 0xdadadadadadadada) <<< 64) ||| 0xdadadadadadadada) <<< 64) ||| 0xdadadadadadadada)
  | 14 => ((((((((0x4a21e9b4f0f0f0f0 <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0)
  | 15 => ((((((((0x4a72c9b0d2d2d2d2 <<< 64) ||| 0xd2d2d2d2d2d2d2d2) <<< 64) ||| 0xd2d2d2d2d2d2d2d2) <<< 64) ||| 0xd2d2d2d2d2d2d2d2) <<< 64) ||| 0xd2d2d2d2d2d2d2d2)
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => ((((((((0xa55614000a0a0a0a <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a)
  | 1 => ((((((((0xa55614000a0a0a0a <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a)
  | 2 => ((((((((0xa55614000a0a0a0a <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a)
  | 3 => ((((((((0xa55614000a0a0a0a <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a)
  | 4 => ((((((((0xa556140002020202 <<< 64) ||| 0x202020202020202) <<< 64) ||| 0x202020202020202) <<< 64) ||| 0x202020202020202) <<< 64) ||| 0x202020202020202)
  | 5 => ((((((((0xa55614000a0a0a0a <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a)
  | 6 => ((((((((0xa55614090b0b0b0b <<< 64) ||| 0xb0b0b0b0b0b0b0b) <<< 64) ||| 0xb0b0b0b0b0b0b0b) <<< 64) ||| 0xb0b0b0b0b0b0b0b) <<< 64) ||| 0xb0b0b0b0b0b0b0b)
  | 7 => ((((((((0xa5561c901a1a1a1a <<< 64) ||| 0x1a1a1a1a1a1a1a1a) <<< 64) ||| 0x1a1a1a1a1a1a1a1a) <<< 64) ||| 0x1a1a1a1a1a1a1a1a) <<< 64) ||| 0x1a1a1a1a1a1a1a1a)
  | 8 => ((((((((0xa55734042a2a2a2a <<< 64) ||| 0x2a2a2a2a2a2a2a2a) <<< 64) ||| 0x2a2a2a2a2a2a2a2a) <<< 64) ||| 0x2a2a2a2a2a2a2a2a) <<< 64) ||| 0x2a2a2a2a2a2a2a2a)
  | 9 => ((((((((0xa57654204a4a4a4a <<< 64) ||| 0x4a4a4a4a4a4a4a4a) <<< 64) ||| 0x4a4a4a4a4a4a4a4a) <<< 64) ||| 0x4a4a4a4a4a4a4a4a) <<< 64) ||| 0x4a4a4a4a4a4a4a4a)
  | 10 => ((((((((0xef76ddb0dadadada <<< 64) ||| 0xdadadadadadadada) <<< 64) ||| 0xdadadadadadadada) <<< 64) ||| 0xdadadadadadadada) <<< 64) ||| 0xdadadadadadadada)
  | 11 => ((((((((0x1088024b05050505 <<< 64) ||| 0x505050505050505) <<< 64) ||| 0x505050505050505) <<< 64) ||| 0x505050505050505) <<< 64) ||| 0x505050505050505)
  | 12 => ((((((((0x1089224624242424 <<< 64) ||| 0x2424242424242424) <<< 64) ||| 0x2424242424242424) <<< 64) ||| 0x2424242424242424) <<< 64) ||| 0x2424242424242424)
  | 13 => ((((((((0x1089224f25252525 <<< 64) ||| 0x2525252525252525) <<< 64) ||| 0x2525252525252525) <<< 64) ||| 0x2525252525252525) <<< 64) ||| 0x2525252525252525)
  | 14 => ((((((((0x5a28cbb9d1d1d1d1 <<< 64) ||| 0xd1d1d1d1d1d1d1d1) <<< 64) ||| 0xd1d1d1d1d1d1d1d1) <<< 64) ||| 0xd1d1d1d1d1d1d1d1) <<< 64) ||| 0xd1d1d1d1d1d1d1d1)
  | 15 => ((((((((0x58a96aff75757575 <<< 64) ||| 0x7575757575757575) <<< 64) ||| 0x7575757575757575) <<< 64) ||| 0x7575757575757575) <<< 64) ||| 0x7575757575757575)
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => ((((((((0x5a89abdfb5b5b5b5 <<< 64) ||| 0xb5b5b5b5b5b5b5b5) <<< 64) ||| 0xb5b5b5b5b5b5b5b5) <<< 64) ||| 0xb5b5b5b5b5b5b5b5) <<< 64) ||| 0xb5b5b5b5b5b5b5b5)
  | 1 => ((((((((0x5aa8cbfbd5d5d5d5 <<< 64) ||| 0xd5d5d5d5d5d5d5d5) <<< 64) ||| 0xd5d5d5d5d5d5d5d5) <<< 64) ||| 0xd5d5d5d5d5d5d5d5) <<< 64) ||| 0xd5d5d5d5d5d5d5d5)
  | 2 => ((((((((0x5aa9e124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 3 => ((((((((0x5aa9ebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 4 => ((((((((0x5aa9e124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 5 => ((((((((0x5aa9e36fe5e5e5e5 <<< 64) ||| 0xe5e5e5e5e5e5e5e5) <<< 64) ||| 0xe5e5e5e5e5e5e5e5) <<< 64) ||| 0xe5e5e5e5e5e5e5e5) <<< 64) ||| 0xe5e5e5e5e5e5e5e5)
  | 6 => ((((((((0x5aa9ebbdf1f1f1f1 <<< 64) ||| 0xf1f1f1f1f1f1f1f1) <<< 64) ||| 0xf1f1f1f1f1f1f1f1) <<< 64) ||| 0xf1f1f1f1f1f1f1f1) <<< 64) ||| 0xf1f1f1f1f1f1f1f1)
  | 7 => ((((((((0x5aa9ebf6f4f4f4f4 <<< 64) ||| 0xf4f4f4f4f4f4f4f4) <<< 64) ||| 0xf4f4f4f4f4f4f4f4) <<< 64) ||| 0xf4f4f4f4f4f4f4f4) <<< 64) ||| 0xf4f4f4f4f4f4f4f4)
  | 8 => ((((((((0x5aa9ebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 9 => ((((((((0x5aa9ebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 10 => ((((((((0x5aa9ebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 11 => ((((((((0x5aa9ebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 12 => ((((((((0x5aa9e124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 13 => ((((((((0x5aa9e124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 14 => ((((((((0x5aa9ebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 15 => ((((((((0xb55e16090b0b0b0b <<< 64) ||| 0xb0b0b0b0b0b0b0b) <<< 64) ||| 0xb0b0b0b0b0b0b0b) <<< 64) ||| 0xb0b0b0b0b0b0b0b) <<< 64) ||| 0xb0b0b0b0b0b0b0b)
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => ((((((((0xb0db364f27272727 <<< 64) ||| 0x2727272727272727) <<< 64) ||| 0x2727272727272727) <<< 64) ||| 0x2727272727272727) <<< 64) ||| 0x2727272727272727)
  | 1 => ((((((((0xb58d364f2d2d2d2d <<< 64) ||| 0x2d2d2d2d2d2d2d2d) <<< 64) ||| 0x2d2d2d2d2d2d2d2d) <<< 64) ||| 0x2d2d2d2d2d2d2d2d) <<< 64) ||| 0x2d2d2d2d2d2d2d2d)
  | 2 => ((((((((0xb5de164b0f0f0f0f <<< 64) ||| 0xf0f0f0f0f0f0f0f) <<< 64) ||| 0xf0f0f0f0f0f0f0f) <<< 64) ||| 0xf0f0f0f0f0f0f0f) <<< 64) ||| 0xf0f0f0f0f0f0f0f)
  | 3 => ((((((((0xb5df364f2f2f2f2f <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f)
  | 4 => ((((((((0xb5df224f25252525 <<< 64) ||| 0x2525252525252525) <<< 64) ||| 0x2525252525252525) <<< 64) ||| 0x2525252525252525) <<< 64) ||| 0x2525252525252525)
  | 5 => ((((((((0xb5df360d23232323 <<< 64) ||| 0x2323232323232323) <<< 64) ||| 0x2323232323232323) <<< 64) ||| 0x2323232323232323) <<< 64) ||| 0x2323232323232323)
  | 6 => ((((((((0xb5df364f2f2f2f2f <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f)
  | 7 => ((((((((0xb5df364f2f2f2f2f <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f) <<< 64) ||| 0x2f2f2f2f2f2f2f2f)
  | 8 => ((((((((0xf87a5eb953535353 <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353)
  | 9 => ((((((((0xff849fd29c9c9c9c <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c)
  | 10 => ((((((((0xfffedffbdfdfdfdf <<< 64) ||| 0xdfdfdfdfdfdfdfdf) <<< 64) ||| 0xdfdfdfdfdfdfdfdf) <<< 64) ||| 0xdfdfdfdfdfdfdfdf) <<< 64) ||| 0xdfdfdfdfdfdfdfdf)
  | 11 => ((((((((0xfffff76fefefefef <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef)
  | 12 => ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 13 => ((((((((0xffffe124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 14 => ((((((((0xfffff524eaeaeaea <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea)
  | 15 => ((((((((0xffffffbdf3f3f3f3 <<< 64) ||| 0xf3f3f3f3f3f3f3f3) <<< 64) ||| 0xf3f3f3f3f3f3f3f3) <<< 64) ||| 0xf3f3f3f3f3f3f3f3) <<< 64) ||| 0xf3f3f3f3f3f3f3f3)
  | _ => 0
def p2At_b4 : Nat → Nat
  | 0 => ((((((((0xfffffffff7f7f7f7 <<< 64) ||| 0xf7f7f7f7f7f7f7f7) <<< 64) ||| 0xf7f7f7f7f7f7f7f7) <<< 64) ||| 0xf7f7f7f7f7f7f7f7) <<< 64) ||| 0xf7f7f7f7f7f7f7f7)
  | 1 => ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 2 => ((((((((0xe777fdff0a0a0a0a <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a) <<< 64) ||| 0xa0a0a0a0a0a0a0a)
  | 3 => ((((((((0xf87a5eb953535353 <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353)
  | 4 => ((((((((0xf87a5eb953535353 <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353) <<< 64) ||| 0x5353535353535353)
  | 5 => ((((((((0xfa7adfb9d3d3d3d3 <<< 64) ||| 0xd3d3d3d3d3d3d3d3) <<< 64) ||| 0xd3d3d3d3d3d3d3d3) <<< 64) ||| 0xd3d3d3d3d3d3d3d3) <<< 64) ||| 0xd3d3d3d3d3d3d3d3)
  | 6 => ((((((((0xfd7e5eb95b5b5b5b <<< 64) ||| 0x5b5b5b5b5b5b5b5b) <<< 64) ||| 0x5b5b5b5b5b5b5b5b) <<< 64) ||| 0x5b5b5b5b5b5b5b5b) <<< 64) ||| 0x5b5b5b5b5b5b5b5b)
  | 7 => ((((((((0xf8fb7eff77777777 <<< 64) ||| 0x7777777777777777) <<< 64) ||| 0x7777777777777777) <<< 64) ||| 0x7777777777777777) <<< 64) ||| 0x7777777777777777)
  | 8 => ((((((((0xfadbbfdfb7b7b7b7 <<< 64) ||| 0xb7b7b7b7b7b7b7b7) <<< 64) ||| 0xb7b7b7b7b7b7b7b7) <<< 64) ||| 0xb7b7b7b7b7b7b7b7) <<< 64) ||| 0xb7b7b7b7b7b7b7b7)
  | 9 => ((((((((0xfafbe124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 10 => ((((((((0xfafbf76fe7e7e7e7 <<< 64) ||| 0xe7e7e7e7e7e7e7e7) <<< 64) ||| 0xe7e7e7e7e7e7e7e7) <<< 64) ||| 0xe7e7e7e7e7e7e7e7) <<< 64) ||| 0xe7e7e7e7e7e7e7e7)
  | 11 => ((((((((0xfafbfff6f4f4f4f4 <<< 64) ||| 0xf4f4f4f4f4f4f4f4) <<< 64) ||| 0xf4f4f4f4f4f4f4f4) <<< 64) ||| 0xf4f4f4f4f4f4f4f4) <<< 64) ||| 0xf4f4f4f4f4f4f4f4)
  | 12 => ((((((((0xfafbfffff7f7f7f7 <<< 64) ||| 0xf7f7f7f7f7f7f7f7) <<< 64) ||| 0xf7f7f7f7f7f7f7f7) <<< 64) ||| 0xf7f7f7f7f7f7f7f7) <<< 64) ||| 0xf7f7f7f7f7f7f7f7)
  | 13 => ((((((((0xfdff6aff75757575 <<< 64) ||| 0x7575757575757575) <<< 64) ||| 0x7575757575757575) <<< 64) ||| 0x7575757575757575) <<< 64) ||| 0x7575757575757575)
  | 14 => ((((((((0xfdff7ef67c7c7c7c <<< 64) ||| 0x7c7c7c7c7c7c7c7c) <<< 64) ||| 0x7c7c7c7c7c7c7c7c) <<< 64) ||| 0x7c7c7c7c7c7c7c7c) <<< 64) ||| 0x7c7c7c7c7c7c7c7c)
  | 15 => ((((((((0xfdff7eff7f7f7f7f <<< 64) ||| 0x7f7f7f7f7f7f7f7f) <<< 64) ||| 0x7f7f7f7f7f7f7f7f) <<< 64) ||| 0x7f7f7f7f7f7f7f7f) <<< 64) ||| 0x7f7f7f7f7f7f7f7f)
  | _ => 0
def p2At_b5 : Nat → Nat
  | 0 => ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 1 => ((((((((0xff849fd29c9c9c9c <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c)
  | 2 => ((((((((0xff849fd29c9c9c9c <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c) <<< 64) ||| 0x9c9c9c9c9c9c9c9c)
  | 3 => ((((((((0xffa4dff2dcdcdcdc <<< 64) ||| 0xdcdcdcdcdcdcdcdc) <<< 64) ||| 0xdcdcdcdcdcdcdcdc) <<< 64) ||| 0xdcdcdcdcdcdcdcdc) <<< 64) ||| 0xdcdcdcdcdcdcdcdc)
  | 4 => ((((((((0xffd69fd29e9e9e9e <<< 64) ||| 0x9e9e9e9e9e9e9e9e) <<< 64) ||| 0x9e9e9e9e9e9e9e9e) <<< 64) ||| 0x9e9e9e9e9e9e9e9e) <<< 64) ||| 0x9e9e9e9e9e9e9e9e)
  | 5 => ((((((((0xffade124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 6 => ((((((((0xffadfffffdfdfdfd <<< 64) ||| 0xfdfdfdfdfdfdfdfd) <<< 64) ||| 0xfdfdfdfdfdfdfdfd) <<< 64) ||| 0xfdfdfdfdfdfdfdfd) <<< 64) ||| 0xfdfdfdfdfdfdfdfd)
  | 7 => ((((((((0xffdfbfdfbfbfbfbf <<< 64) ||| 0xbfbfbfbfbfbfbfbf) <<< 64) ||| 0xbfbfbfbfbfbfbfbf) <<< 64) ||| 0xbfbfbfbfbfbfbfbf) <<< 64) ||| 0xbfbfbfbfbfbfbfbf)
  | 8 => ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 9 => ((((((((0xfffecbfbd5d5d5d5 <<< 64) ||| 0xd5d5d5d5d5d5d5d5) <<< 64) ||| 0xd5d5d5d5d5d5d5d5) <<< 64) ||| 0xd5d5d5d5d5d5d5d5) <<< 64) ||| 0xd5d5d5d5d5d5d5d5)
  | 10 => ((((((((0xfffed76bcfcfcfcf <<< 64) ||| 0xcfcfcfcfcfcfcfcf) <<< 64) ||| 0xcfcfcfcfcfcfcfcf) <<< 64) ||| 0xcfcfcfcfcfcfcfcf) <<< 64) ||| 0xcfcfcfcfcfcfcfcf)
  | 11 => ((((((((0xfffedffbdfdfdfdf <<< 64) ||| 0xdfdfdfdfdfdfdfdf) <<< 64) ||| 0xdfdfdfdfdfdfdfdf) <<< 64) ||| 0xdfdfdfdfdfdfdfdf) <<< 64) ||| 0xdfdfdfdfdfdfdfdf)
  | 12 => ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 13 => ((((((((0xffffffffffffffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)
  | 14 => ((((((((0xffffe124e0e0e0e0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0) <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 15 => ((((((((0xffffe9b4f0f0f0f0 <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0) <<< 64) ||| 0xf0f0f0f0f0f0f0f0)
  | _ => 0
def p2At_b6 : Nat → Nat
  | 0 => ((((((((0xfffff524eaeaeaea <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea)
  | 1 => ((((((((0xfffff524eaeaeaea <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea) <<< 64) ||| 0xeaeaeaeaeaeaeaea)
  | 2 => ((((((((0xffffe36fe5e5e5e5 <<< 64) ||| 0xe5e5e5e5e5e5e5e5) <<< 64) ||| 0xe5e5e5e5e5e5e5e5) <<< 64) ||| 0xe5e5e5e5e5e5e5e5) <<< 64) ||| 0xe5e5e5e5e5e5e5e5)
  | 3 => ((((((((0xffffebfff5f5f5f5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5) <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 4 => ((((((((0xfffff76fefefefef <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef)
  | 5 => ((((((((0xfffff76fefefefef <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef) <<< 64) ||| 0xefefefefefefefef)
  | 6 => ((((((((0xffffffbdf3f3f3f3 <<< 64) ||| 0xf3f3f3f3f3f3f3f3) <<< 64) ||| 0xf3f3f3f3f3f3f3f3) <<< 64) ||| 0xf3f3f3f3f3f3f3f3) <<< 64) ||| 0xf3f3f3f3f3f3f3f3)
  | 7 => ((((((((0xfffffff6fcfcfcfc <<< 64) ||| 0xfcfcfcfcfcfcfcfc) <<< 64) ||| 0xfcfcfcfcfcfcfcfc) <<< 64) ||| 0xfcfcfcfcfcfcfcfc) <<< 64) ||| 0xfcfcfcfcfcfcfcfc)
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | 4 => p2At_b4 (i % 16)
  | 5 => p2At_b5 (i % 16)
  | 6 => p2At_b6 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 104 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 104 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 104 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 104 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 15
  | 6 => 106
  | 7 => 141
  | 8 => 15
  | 9 => 1
  | _ => 0
def st_4 : Nat → List Nat
  | 0 => [32,36,50,66,67]
  | 1 => [40,59,66,79,81]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0x13c552c4
  | 1 => 0x41fbd3a6
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [36,40,54,66,68,81]
  | 1 => [40,54,62,66,67,81]
  | 2 => [36,41,54,66,67,81]
  | 3 => [40,54,59,66,67,81]
  | 4 => [40,50,66,67,87,100]
  | 5 => [36,40,50,66,67,87]
  | 6 => [35,36,54,66,67,81]
  | 7 => [32,36,54,66,67,91]
  | 8 => [32,40,50,66,67,94]
  | 9 => [40,54,66,78,91,94]
  | 10 => [36,42,54,66,67,81]
  | 11 => [36,40,51,66,67,81]
  | 12 => [36,40,54,56,57,66]
  | 13 => [34,35,54,66,67,81]
  | 14 => [40,45,54,66,67,81]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0x8a28f48
  | 1 => 0x154f04f2
  | 2 => 0x22bdeb7e
  | 3 => 0x27791056
  | 4 => 0x53cc0627
  | 5 => 0x55c10b7e
  | 6 => 0x5735ba38
  | 7 => 0x5d208b50
  | 8 => 0x63025817
  | 9 => 0x695464d7
  | 10 => 0x84adc0eb
  | 11 => 0x949a94a7
  | 12 => 0x9fc2acf6
  | 13 => 0xb044292f
  | 14 => 0xdc9c8da1
  | _ => 0

def st_6_b0 : Nat → List Nat
  | 0 => [0,11,40,66,67,81]
  | 1 => [29,33,54,66,67,81,94]
  | 2 => [11,40,54,66,67,81,97]
  | 3 => [40,51,66,67,81,94]
  | 4 => [1,5,21,54,66,67]
  | 5 => [29,39,54,66,67,81,94]
  | 6 => [23,40,54,66,67,81,94]
  | 7 => [40,54,57,61,66,67]
  | 8 => [40,54,66,67,81,89,94]
  | 9 => [20,40,54,66,67,81,94]
  | 10 => [40,47,54,66,67,81,94]
  | 11 => [40,54,66,67,75,81,94]
  | 12 => [1,11,21,66,67,81]
  | 13 => [5,21,36,54,66,67]
  | 14 => [5,8,21,54,66,94]
  | 15 => [40,54,66,67,81,84,97]
  | _ => []
def st_6_b1 : Nat → List Nat
  | 0 => [40,54,56,57,66,94]
  | 1 => [31,36,54,66,67,81]
  | 2 => [11,21,36,66,67,81]
  | 3 => [8,11,21,66,81,94]
  | 4 => [13,40,54,66,67,81,94]
  | 5 => [38,40,54,66,81,91,94]
  | 6 => [40,50,66,79,81,94]
  | 7 => [36,40,46,54,66,67,81]
  | 8 => [36,40,49,54,66,67,81]
  | 9 => [40,43,54,66,67,81,94]
  | 10 => [17,40,54,66,67,81,94]
  | 11 => [27,40,54,66,67,81,94]
  | 12 => [5,21,54,66,67,97]
  | 13 => [40,54,66,67,72,81,94]
  | 14 => [40,54,66,67,81,91,100]
  | 15 => [18,40,54,66,67,81,94]
  | _ => []
def st_6_b2 : Nat → List Nat
  | 0 => [11,21,66,67,81,97]
  | 1 => [9,36,40,54,66,67,81]
  | 2 => [29,40,50,66,67,81,94]
  | 3 => [36,40,54,55,66,67,81]
  | 4 => [40,44,46,54,66,67,81]
  | 5 => [36,40,54,66,67,81,83]
  | 6 => [36,40,54,57,65,66,67]
  | 7 => [28,40,54,66,67,81,94]
  | 8 => [0,8,40,54,66,81]
  | 9 => [40,54,63,66,67,81,94]
  | 10 => [16,29,40,66,67,81,94]
  | 11 => [22,40,54,66,67,81,94]
  | 12 => [4,40,54,66,67,94]
  | 13 => [40,54,66,67,81,91,97]
  | 14 => [7,36,40,54,66,67,81]
  | 15 => [40,54,55,66,67,81,97]
  | _ => []
def st_6_b3 : Nat → List Nat
  | 0 => [40,54,66,67,78,81,94]
  | 1 => [36,40,54,66,67,81,88]
  | 2 => [5,40,54,66,67,97]
  | 3 => [30,40,54,66,67,81,94]
  | 4 => [40,54,66,79,91,94,103]
  | 5 => [40,54,66,67,77,81,94]
  | 6 => [15,40,54,66,67,81,94]
  | 7 => [40,54,64,66,67,81,94]
  | 8 => [11,40,66,67,81,97]
  | 9 => [32,36,54,66,67,81,87]
  | 10 => [19,40,54,66,67,81,94]
  | 11 => [40,54,65,66,67,81,97]
  | 12 => [2,36,40,54,66,67,81]
  | 13 => [32,36,40,54,66,67,81]
  | 14 => [40,54,66,67,82,94]
  | 15 => [40,41,54,66,67,81,94]
  | _ => []
def st_6_b4 : Nat → List Nat
  | 0 => [40,50,54,66,67,87,94]
  | 1 => [36,40,54,66,67,81,93]
  | 2 => [6,36,40,54,66,67,81]
  | 3 => [14,40,54,66,67,81,94]
  | 4 => [1,5,11,40,66,67]
  | 5 => [12,40,54,66,67,81,94]
  | 6 => [0,21,54,66,67,81]
  | 7 => [5,11,36,40,66,67]
  | 8 => [5,8,11,40,66,94]
  | 9 => [40,54,66,67,74,81,94]
  | 10 => [33,36,40,54,66,67,81]
  | 11 => [40,54,66,67,79,81,97]
  | 12 => [40,50,54,66,67,81,100]
  | 13 => [36,40,54,66,67,70,81]
  | 14 => [36,40,50,54,66,67,81]
  | 15 => [25,40,54,66,67,81,94]
  | _ => []
def st_6_b5 : Nat → List Nat
  | 0 => [36,40,54,66,67,87,91]
  | 1 => [16,36,40,54,66,67,81]
  | 2 => [35,40,54,66,67,81,94]
  | 3 => [40,48,54,66,67,73,81]
  | 4 => [16,40,55,66,67,81,94]
  | 5 => [32,40,54,66,67,91,94]
  | 6 => [33,36,54,66,67,81]
  | 7 => [40,51,54,66,67,81,94]
  | 8 => [10,36,40,54,66,67,81]
  | 9 => [36,40,54,66,67,71,81]
  | 10 => [16,40,54,66,67,81,96]
  | 11 => [16,40,54,66,67,81,97]
  | 12 => [26,36,40,54,66,67,81]
  | 13 => [21,40,54,66,67,81,96]
  | 14 => [1,5,8,40,54,66]
  | 15 => [5,8,36,40,54,66]
  | _ => []
def st_6_b6 : Nat → List Nat
  | 0 => [40,54,66,67,81,86,97]
  | 1 => [35,54,66,67,81,94]
  | 2 => [40,54,60,66,67,81,94]
  | 3 => [36,40,54,66,67,81,92]
  | 4 => [21,54,66,67,81,96]
  | 5 => [24,40,54,66,67,81,94]
  | 6 => [29,40,54,66,67,81,97]
  | 7 => [33,36,54,66,67,81,91]
  | 8 => [40,54,66,67,81,90,94]
  | 9 => [40,54,58,66,67,81,94]
  | _ => []
def st_6 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_6_b0 (i % 16)
  | 1 => st_6_b1 (i % 16)
  | 2 => st_6_b2 (i % 16)
  | 3 => st_6_b3 (i % 16)
  | 4 => st_6_b4 (i % 16)
  | 5 => st_6_b5 (i % 16)
  | 6 => st_6_b6 (i % 16)
  | _ => []

def ht_6_b0 : Nat → Nat
  | 0 => 0x104b42a
  | 1 => 0x2d9ded0
  | 2 => 0x7ece029
  | 3 => 0x8c07176
  | 4 => 0x97f4255
  | 5 => 0x9acb384
  | 6 => 0x9bde8e1
  | 7 => 0xa077844
  | 8 => 0xd152e4a
  | 9 => 0xdb9ad4e
  | 10 => 0xe1170b1
  | 11 => 0xeabbbcd
  | 12 => 0x108dfb00
  | 13 => 0x10d6ef02
  | 14 => 0x1182c6e9
  | 15 => 0x11f8956b
  | _ => 0
def ht_6_b1 : Nat → Nat
  | 0 => 0x13e889c5
  | 1 => 0x170d28fa
  | 2 => 0x17e5a7ad
  | 3 => 0x18917f94
  | 4 => 0x18b4aa2b
  | 5 => 0x1a5f09bd
  | 6 => 0x20a99be1
  | 7 => 0x225902f9
  | 8 => 0x241418ae
  | 9 => 0x25651281
  | 10 => 0x256a2da7
  | 11 => 0x28d0b9a8
  | 12 => 0x2a410c03
  | 13 => 0x2b77caf0
  | 14 => 0x2e08640a
  | 15 => 0x2e19d206
  | _ => 0
def ht_6_b2 : Nat → Nat
  | 0 => 0x314fc4ae
  | 1 => 0x3357dbf8
  | 2 => 0x35c3171d
  | 3 => 0x3645cdbc
  | 4 => 0x390162f8
  | 5 => 0x39ce9729
  | 6 => 0x39d05057
  | 7 => 0x3ac40a99
  | 8 => 0x3fd12901
  | 9 => 0x4173da3e
  | 10 => 0x45379532
  | 11 => 0x48a0c9da
  | 12 => 0x49473550
  | 13 => 0x49678662
  | 14 => 0x4a3c31bd
  | 15 => 0x4fafeabd
  | _ => 0
def ht_6_b3 : Nat → Nat
  | 0 => 0x5047705c
  | 1 => 0x52464216
  | 2 => 0x557f5c91
  | 3 => 0x55fd98a9
  | 4 => 0x564dfa16
  | 5 => 0x58bd7e38
  | 6 => 0x5a4238f3
  | 7 => 0x5affc35a
  | 8 => 0x5c8e153c
  | 9 => 0x5e33ae0e
  | 10 => 0x5ef22cfa
  | 11 => 0x5f8be16a
  | 12 => 0x61d151f7
  | 13 => 0x63e85c2b
  | 14 => 0x667b89e2
  | 15 => 0x71faf0d1
  | _ => 0
def ht_6_b4 : Nat → Nat
  | 0 => 0x7545b33a
  | 1 => 0x78250791
  | 2 => 0x78ba69f2
  | 3 => 0x79716f92
  | 4 => 0x82771924
  | 5 => 0x85079a63
  | 6 => 0x880cdd5b
  | 7 => 0x89cec5d1
  | 8 => 0x8a7a9db8
  | 9 => 0x8c120b35
  | 10 => 0x8ed0210c
  | 11 => 0x8ff88066
  | 12 => 0x900bf66b
  | 13 => 0x911ef127
  | 14 => 0x9200fbc2
  | 15 => 0x95259173
  | _ => 0
def ht_6_b5 : Nat → Nat
  | 0 => 0x9f1c440a
  | 1 => 0xa17579d7
  | 2 => 0xa672bf8b
  | 3 => 0xa98ae791
  | 4 => 0xab17e77b
  | 5 => 0xac5d90a3
  | 6 => 0xb3b8f888
  | 7 => 0xb41f3c63
  | 8 => 0xb4cc6c9e
  | 9 => 0xb8c55b4f
  | 10 => 0xb920dd7c
  | 11 => 0xbadf96d8
  | 12 => 0xbc6cc413
  | 13 => 0xbceead95
  | 14 => 0xc1438dfb
  | 15 => 0xc89b3aa8
  | _ => 0
def ht_6_b6 : Nat → Nat
  | 0 => 0xc96eb512
  | 1 => 0xcb5b9707
  | 2 => 0xdd244168
  | 3 => 0xde8c5845
  | 4 => 0xe1d78511
  | 5 => 0xe5752c6c
  | 6 => 0xe9cf9874
  | 7 => 0xee4befef
  | 8 => 0xf61f6178
  | 9 => 0xfbe92245
  | _ => 0
def ht_6 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_6_b0 (i % 16)
  | 1 => ht_6_b1 (i % 16)
  | 2 => ht_6_b2 (i % 16)
  | 3 => ht_6_b3 (i % 16)
  | 4 => ht_6_b4 (i % 16)
  | 5 => ht_6_b5 (i % 16)
  | 6 => ht_6_b6 (i % 16)
  | _ => 0

def st_7_b0 : Nat → List Nat
  | 0 => [11,40,66,67,81,94,95]
  | 1 => [5,40,54,65,66,67,94]
  | 2 => [11,40,66,67,81,94,102]
  | 3 => [33,40,54,66,67,81,94]
  | 4 => [40,54,65,66,67,81,94,102]
  | 5 => [40,54,66,67,70,81,94]
  | 6 => [40,50,54,66,67,81,94]
  | 7 => [40,54,66,67,76,81,94,99]
  | 8 => [29,40,54,66,67,71,81,94]
  | 9 => [11,40,65,66,67,81,94]
  | 10 => [39,40,54,66,67,81,94]
  | 11 => [21,54,66,67,81,94,99]
  | 12 => [40,54,66,67,81,87,94,99]
  | 13 => [26,29,40,54,66,67,81,94]
  | 14 => [21,40,54,66,67,81,94,101]
  | 15 => [40,54,66,67,81,97]
  | _ => []
def st_7_b1 : Nat → List Nat
  | 0 => [21,54,66,67,76,81,94]
  | 1 => [29,40,54,66,67,81,94,99]
  | 2 => [40,54,66,67,76,81,87,94]
  | 3 => [11,21,40,54,66,67,81,94]
  | 4 => [40,54,66,67,87,91,94]
  | 5 => [21,54,66,67,81,87,94]
  | 6 => [37,40,54,66,67,81,94]
  | 7 => [16,40,54,66,67,81,94]
  | 8 => [29,40,54,66,67,76,81,94]
  | 9 => [21,40,54,66,67,81,94,97]
  | 10 => [40,54,66,67,81,86,94,101]
  | 11 => [21,29,54,66,67,81,94]
  | 12 => [40,48,54,66,67,81,94]
  | 13 => [29,40,54,66,67,81,87,94]
  | 14 => [21,40,54,66,67,81,84,94]
  | 15 => [11,40,54,66,67,81,86,94]
  | _ => []
def st_7_b2 : Nat → List Nat
  | 0 => [1,40,54,66,67,81,91]
  | 1 => [10,40,54,66,67,81,94]
  | 2 => [40,54,66,67,71,81,94]
  | 3 => [11,40,54,66,67,81,94,99]
  | 4 => [36,40,54,66,67,81,91]
  | 5 => [26,40,54,66,67,81,94]
  | 6 => [5,40,54,66,67,79,94]
  | 7 => [21,54,66,67,81,94,101]
  | 8 => [40,54,66,81,91,94,102]
  | 9 => [1,5,40,54,66,67]
  | 10 => [11,21,54,66,67,81,94]
  | 11 => [29,40,54,66,67,81,94,101]
  | 12 => [11,40,66,67,79,81,94]
  | 13 => [29,40,54,66,67,81,94,98]
  | 14 => [1,11,40,66,67,81]
  | 15 => [5,36,40,54,66,67]
  | _ => []
def st_7_b3 : Nat → List Nat
  | 0 => [21,54,66,67,81,94,97]
  | 1 => [5,8,40,54,66,94]
  | 2 => [40,54,66,67,79,81,94,103]
  | 3 => [33,40,54,66,67,81,91,94]
  | 4 => [11,29,40,54,66,67,81,94]
  | 5 => [40,53,54,66,67,81,94]
  | 6 => [1,40,54,65,66,67,81]
  | 7 => [40,50,54,66,67,81,91,94]
  | 8 => [21,54,66,67,81,84,94]
  | 9 => [11,36,40,66,67,81]
  | 10 => [8,11,40,66,81,94]
  | 11 => [40,54,66,67,81,85,86]
  | 12 => [36,40,54,65,66,67,81]
  | 13 => [8,40,54,66,81,94,103]
  | 14 => [40,54,66,67,80,81,94]
  | 15 => [40,54,66,67,81,92,94]
  | _ => []
def st_7_b4 : Nat → List Nat
  | 0 => [40,49,54,66,67,81,86,94]
  | 1 => [21,40,54,66,67,81,91,94]
  | 2 => [11,40,54,66,67,69,81,94]
  | 3 => [21,40,54,55,66,67,81,94]
  | 4 => [40,54,66,67,69,81,94]
  | 5 => [5,21,40,54,66,67,94]
  | 6 => [21,40,54,66,67,81,94,102]
  | 7 => [31,40,54,66,67,81,94]
  | 8 => [40,54,61,65,66,67,81]
  | 9 => [11,21,40,66,67,81,94]
  | 10 => [21,40,54,65,66,67,81,94]
  | 11 => [3,40,54,66,67,81,94]
  | 12 => [40,54,66,67,81,86,94,102]
  | 13 => [1,40,54,66,67,79,81]
  | 14 => [40,54,66,67,81,91,94,99]
  | 15 => [40,54,56,65,66,81,94]
  | _ => []
def st_7_b5 : Nat → List Nat
  | 0 => [11,40,66,67,81,86,94]
  | 1 => [40,54,65,66,67,81,86,94]
  | 2 => [36,40,54,66,67,79,81]
  | 3 => [10,11,40,66,67,81,94]
  | 4 => [21,54,66,67,81,91,94]
  | 5 => [5,40,54,66,67,94,99]
  | 6 => [29,40,54,66,67,81,91,94]
  | 7 => [21,54,55,66,67,81,94]
  | 8 => [5,40,54,66,67,76,94]
  | 9 => [11,40,66,67,81,94,99]
  | 10 => [5,21,54,66,67,94]
  | 11 => [40,54,65,66,67,81,94,99]
  | 12 => [21,54,66,67,81,94,102]
  | 13 => [5,29,40,54,66,67,94]
  | 14 => [11,21,66,67,81,94]
  | 15 => [29,40,54,66,67,81,94,102]
  | _ => []
def st_7_b6 : Nat → List Nat
  | 0 => [21,54,65,66,67,81,94]
  | 1 => [11,40,46,54,66,67,81,94]
  | 2 => [11,29,40,66,67,81,94]
  | 3 => [29,40,54,65,66,67,81,94]
  | 4 => [40,46,54,66,67,81,94]
  | 5 => [40,54,66,67,81,91,94,101]
  | 6 => [21,40,54,66,67,79,81,94]
  | 7 => [11,40,54,66,67,81,91,94]
  | 8 => [1,21,40,54,66,67,81]
  | 9 => [5,40,54,66,67,94,101]
  | 10 => [21,36,40,54,66,67,81]
  | 11 => [9,40,54,66,67,81,94]
  | 12 => [1,40,54,66,67,81,86]
  | 13 => [5,11,40,54,66,67,94]
  | 14 => [40,54,55,66,67,81,94]
  | 15 => [11,40,66,67,81,94,101]
  | _ => []
def st_7_b7 : Nat → List Nat
  | 0 => [11,40,66,67,69,81,94]
  | 1 => [11,40,54,66,67,81,94,95]
  | 2 => [11,40,54,66,67,81,94,102]
  | 3 => [32,40,54,66,67,81,87,94]
  | 4 => [36,40,54,66,67,81,86]
  | 5 => [0,40,54,66,67,81]
  | 6 => [29,54,65,66,67,81,94]
  | 7 => [7,40,54,66,67,81,94]
  | 8 => [21,40,54,66,67,81,97]
  | 9 => [1,21,54,66,67,81]
  | 10 => [16,21,40,54,66,67,81,94]
  | 11 => [1,29,40,54,66,67,81]
  | 12 => [21,36,54,66,67,81]
  | 13 => [29,36,40,54,66,67,81]
  | 14 => [21,40,54,66,67,81,86,94]
  | 15 => [2,40,54,66,67,81,94]
  | _ => []
def st_7_b8 : Nat → List Nat
  | 0 => [21,54,66,67,81,97]
  | 1 => [11,40,46,66,67,81,94]
  | 2 => [21,40,54,66,67,81,94,99]
  | 3 => [1,11,40,54,66,67,81]
  | 4 => [29,40,65,66,67,81,94]
  | 5 => [16,21,54,66,67,81,94]
  | 6 => [40,54,66,67,81,93,94]
  | 7 => [11,36,40,54,66,67,81]
  | 8 => [11,40,66,67,81,91,94]
  | 9 => [21,29,40,54,66,67,81,94]
  | 10 => [40,54,65,66,67,81,91,94]
  | 11 => [40,54,66,67,76,81,86,94]
  | 12 => [40,52,54,66,67,81,94]
  | _ => []
def st_7 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_7_b0 (i % 16)
  | 1 => st_7_b1 (i % 16)
  | 2 => st_7_b2 (i % 16)
  | 3 => st_7_b3 (i % 16)
  | 4 => st_7_b4 (i % 16)
  | 5 => st_7_b5 (i % 16)
  | 6 => st_7_b6 (i % 16)
  | 7 => st_7_b7 (i % 16)
  | 8 => st_7_b8 (i % 16)
  | _ => []

def ht_7_b0 : Nat → Nat
  | 0 => 0x2f4827
  | 1 => 0xf26ece
  | 2 => 0x1c0cf2f
  | 3 => 0x2f5fddb
  | 4 => 0x4be9b5d
  | 5 => 0x544cdf6
  | 6 => 0x626d891
  | 7 => 0x7a38906
  | 8 => 0x7e64197
  | 9 => 0x8012779
  | 10 => 0x9c8d28f
  | 11 => 0xa5133e1
  | 12 => 0xaf1fed6
  | 13 => 0xb8daa5b
  | 14 => 0xcda5747
  | 15 => 0xed48efb
  | _ => 0
def ht_7_b1 : Nat → Nat
  | 0 => 0x106602d2
  | 1 => 0x108a8de8
  | 2 => 0x1106cdc7
  | 3 => 0x128177ed
  | 4 => 0x134220d9
  | 5 => 0x13b478a2
  | 6 => 0x13ec0a33
  | 7 => 0x159b56a6
  | 8 => 0x169f5cd9
  | 9 => 0x1773f915
  | 10 => 0x179ba568
  | 11 => 0x194d07b4
  | 12 => 0x19728323
  | 13 => 0x19edd2a9
  | 14 => 0x1c8d2d2f
  | 15 => 0x1d42c60e
  | _ => 0
def ht_7_b2 : Nat → Nat
  | 0 => 0x28a5bcb4
  | 1 => 0x28f2496d
  | 2 => 0x2ceb381e
  | 3 => 0x2ea7d59d
  | 4 => 0x2ffd6961
  | 5 => 0x3092a0e2
  | 6 => 0x315f0dca
  | 7 => 0x31c32ec3
  | 8 => 0x3357dd27
  | 9 => 0x34bd92e3
  | 10 => 0x376a4f69
  | 11 => 0x37fc88ca
  | 12 => 0x386dc675
  | 13 => 0x3aa5adab
  | 14 => 0x3bcc4b8e
  | 15 => 0x3c153f90
  | _ => 0
def ht_7_b3 : Nat → Nat
  | 0 => 0x3c5cd091
  | 1 => 0x3cc11777
  | 2 => 0x3d41059b
  | 3 => 0x3d88f542
  | 4 => 0x3da3a970
  | 5 => 0x3e22f7d8
  | 6 => 0x3eca17bc
  | 7 => 0x40b9cff8
  | 8 => 0x417604ab
  | 9 => 0x4323f83b
  | 10 => 0x43cfd022
  | 11 => 0x4514c0b4
  | 12 => 0x4621c469
  | 13 => 0x48a30f48
  | 14 => 0x509f8ca3
  | 15 => 0x52b23514
  | _ => 0
def ht_7_b4 : Nat → Nat
  | 0 => 0x52d41b94
  | 1 => 0x53fc1e26
  | 2 => 0x56cff38d
  | 3 => 0x5a448281
  | 4 => 0x5db7a25f
  | 5 => 0x6013f455
  | 6 => 0x63e020e4
  | 7 => 0x664a2e4d
  | 8 => 0x67103ec5
  | 9 => 0x6722ad00
  | 10 => 0x6a20792e
  | 11 => 0x6d7b8cdc
  | 12 => 0x6ea16f05
  | 13 => 0x6f36b6b8
  | 14 => 0x70227bd6
  | 15 => 0x70f15046
  | _ => 0
def ht_7_b5 : Nat → Nat
  | 0 => 0x71e3fb21
  | 1 => 0x74e1c74f
  | 2 => 0x768e6365
  | 3 => 0x76abcfae
  | 4 => 0x78e4f5a2
  | 5 => 0x7c3a5205
  | 6 => 0x7f1e4fa9
  | 7 => 0x7f2d59fd
  | 8 => 0x824f20f6
  | 9 => 0x83490ab0
  | 10 => 0x84fccbd1
  | 11 => 0x8646d6de
  | 12 => 0x88c8f860
  | 13 => 0x8b3625d8
  | 14 => 0x8c0b847c
  | 15 => 0x8f025267
  | _ => 0
def ht_7_b6 : Nat → Nat
  | 0 => 0x8f0950aa
  | 1 => 0x8f9730f6
  | 2 => 0x9244de83
  | 3 => 0x9542aab1
  | 4 => 0x967edfc8
  | 5 => 0x979476b8
  | 6 => 0x9a8d182a
  | 7 => 0x9d3b975e
  | 8 => 0x9deb9d43
  | 9 => 0xa3ac4ce7
  | 10 => 0xa54349f0
  | 11 => 0xa77db8c7
  | 12 => 0xa8aceb64
  | 13 => 0xa9536d8d
  | 14 => 0xaa6baa8b
  | 15 => 0xaabb0592
  | _ => 0
def ht_7_b7 : Nat → Nat
  | 0 => 0xab7128a0
  | 1 => 0xab8e1314
  | 2 => 0xad1f9a1c
  | 3 => 0xad70b361
  | 4 => 0xb0049811
  | 5 => 0xb34b2de9
  | 6 => 0xba2b822d
  | 7 => 0xbe620e8c
  | 8 => 0xbead66f1
  | 9 => 0xc2d474bf
  | 10 => 0xc5742e9c
  | 11 => 0xc90dcec6
  | 12 => 0xca2c216c
  | 13 => 0xd0657b73
  | 14 => 0xd4034cd6
  | 15 => 0xd5f72ec6
  | _ => 0
def ht_7_b8 : Nat → Nat
  | 0 => 0xe3963e6d
  | 1 => 0xe4386609
  | 2 => 0xe5685c65
  | 3 => 0xe72b167b
  | 4 => 0xe9e3dfc4
  | 5 => 0xea5d0618
  | 6 => 0xec4ae460
  | 7 => 0xee82c328
  | 8 => 0xf1dccc71
  | 9 => 0xf4643038
  | 10 => 0xf4da989f
  | 11 => 0xf63e7977
  | 12 => 0xfd1304b1
  | _ => 0
def ht_7 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_7_b0 (i % 16)
  | 1 => ht_7_b1 (i % 16)
  | 2 => ht_7_b2 (i % 16)
  | 3 => ht_7_b3 (i % 16)
  | 4 => ht_7_b4 (i % 16)
  | 5 => ht_7_b5 (i % 16)
  | 6 => ht_7_b6 (i % 16)
  | 7 => ht_7_b7 (i % 16)
  | 8 => ht_7_b8 (i % 16)
  | _ => 0

def st_8 : Nat → List Nat
  | 0 => [21,40,54,66,67,81,94]
  | 1 => [40,54,66,67,81,86,94]
  | 2 => [40,54,66,67,81,94,99]
  | 3 => [21,54,66,67,81,94]
  | 4 => [40,54,66,67,81,87,94]
  | 5 => [29,40,54,66,67,81,94]
  | 6 => [40,54,66,67,81,94,101]
  | 7 => [11,40,54,66,67,81,94]
  | 8 => [40,54,66,67,81,91,94]
  | 9 => [5,40,54,66,67,94]
  | 10 => [40,54,66,67,81,94,102]
  | 11 => [11,40,66,67,81,94]
  | 12 => [40,54,65,66,67,81,94]
  | 13 => [1,40,54,66,67,81]
  | 14 => [36,40,54,66,67,81]
  | _ => []

def ht_8 : Nat → Nat
  | 0 => 0x196926bf
  | 1 => 0x242a74e0
  | 2 => 0x358f846f
  | 3 => 0x3e51fe3b
  | 4 => 0x3ef2c930
  | 5 => 0x448b5842
  | 6 => 0x5d017f51
  | 7 => 0x62a89ff7
  | 8 => 0xa4234630
  | 9 => 0xb03b1c5f
  | 10 => 0xb40748ee
  | 11 => 0xb749d50a
  | 12 => 0xba47a138
  | 13 => 0xee12c54d
  | 14 => 0xf56a71fa
  | _ => 0

def st_9 : Nat → List Nat
  | 0 => [40,54,66,67,81,94]
  | _ => []

def ht_9 : Nat → Nat
  | 0 => 0x69904ec9
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | 7, i => st_7 i
  | 8, i => st_8 i
  | 9, i => st_9 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | 7, i => ht_7 i
  | 8, i => ht_8 i
  | 9, i => ht_9 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 148
  | 6 => 752
  | 7 => 519
  | 8 => 21
  | _ => 0
def ch_4 : Nat → Nat
  | 0 => 0x1139597a
  | 1 => 0x2b0ff8d9
  | 2 => 0x81d8d50f
  | 3 => 0xb5903354
  | _ => 0

def cv_4 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x5
  | 2 => 0
  | 3 => 0x180314c4307
  | _ => 0

def ch_5_b0 : Nat → Nat
  | 0 => 0xb5e900
  | 1 => 0x2831ae9
  | 2 => 0x40dfcd8
  | 3 => 0x5e0702f
  | 4 => 0x616c2c2
  | 5 => 0x69db9e5
  | 6 => 0x6a6530f
  | 7 => 0x78db69d
  | 8 => 0x8c07176
  | 9 => 0x97ca0cc
  | 10 => 0xd15d59f
  | 11 => 0xe6c3576
  | 12 => 0xed48efb
  | 13 => 0xf0dfe1d
  | 14 => 0xf1d400e
  | 15 => 0x1088d7ad
  | _ => 0
def ch_5_b1 : Nat → Nat
  | 0 => 0x1203045e
  | 1 => 0x1278fa62
  | 2 => 0x14862f0b
  | 3 => 0x15116dbf
  | 4 => 0x15366d23
  | 5 => 0x1658ec56
  | 6 => 0x16e2b9b5
  | 7 => 0x170d28fa
  | 8 => 0x19b17dd4
  | 9 => 0x19efdb98
  | 10 => 0x1be67870
  | 11 => 0x1e645022
  | 12 => 0x2039fdd7
  | 13 => 0x23a8da7f
  | 14 => 0x23eac568
  | 15 => 0x264a926d
  | _ => 0
def ch_5_b2 : Nat → Nat
  | 0 => 0x2651a4b0
  | 1 => 0x2838d621
  | 2 => 0x2adfb6b6
  | 3 => 0x2b37fb26
  | 4 => 0x2c63e232
  | 5 => 0x2c8d664b
  | 6 => 0x2e711d59
  | 7 => 0x2ee25602
  | 8 => 0x2f7669fe
  | 9 => 0x33afb317
  | 10 => 0x34a67d40
  | 11 => 0x350b4e48
  | 12 => 0x350bccd5
  | 13 => 0x364134b4
  | 14 => 0x36b75248
  | 15 => 0x375eed29
  | _ => 0
def ch_5_b3 : Nat → Nat
  | 0 => 0x3c788232
  | 1 => 0x3c9b086a
  | 2 => 0x3d891334
  | 3 => 0x3ded30ec
  | 4 => 0x3f943549
  | 5 => 0x40599961
  | 6 => 0x4083c511
  | 7 => 0x438fc4a2
  | 8 => 0x44a21827
  | 9 => 0x45097fb8
  | 10 => 0x45fe8444
  | 11 => 0x4b9e72ee
  | 12 => 0x4d1da7ca
  | 13 => 0x4e78e0f1
  | 14 => 0x52a5037a
  | 15 => 0x54779ec0
  | _ => 0
def ch_5_b4 : Nat → Nat
  | 0 => 0x557a6966
  | 1 => 0x56f33035
  | 2 => 0x59a32a40
  | 3 => 0x5c715c46
  | 4 => 0x5d395341
  | 5 => 0x62252571
  | 6 => 0x62e093cb
  | 7 => 0x640a1972
  | 8 => 0x660dcf2d
  | 9 => 0x667b89e2
  | 10 => 0x69904ec9
  | 11 => 0x6c29e488
  | 12 => 0x6c7f754c
  | 13 => 0x70bdb689
  | 14 => 0x70e64925
  | 15 => 0x771b6144
  | _ => 0
def ch_5_b5 : Nat → Nat
  | 0 => 0x79e01f3e
  | 1 => 0x7acc2fde
  | 2 => 0x7ada23da
  | 3 => 0x7b520b5b
  | 4 => 0x7d8cc85b
  | 5 => 0x7e857cb4
  | 6 => 0x7f8988f7
  | 7 => 0x80ff69e0
  | 8 => 0x8108dfd4
  | 9 => 0x82ad9563
  | 10 => 0x83e90ed0
  | 11 => 0x867a23aa
  | 12 => 0x871438ea
  | 13 => 0x8779fbe0
  | 14 => 0x881102e7
  | 15 => 0x88775630
  | _ => 0
def ch_5_b6 : Nat → Nat
  | 0 => 0x8888e7a4
  | 1 => 0x899ec2df
  | 2 => 0x8a2fec01
  | 3 => 0x8a7a9a9d
  | 4 => 0x8b355395
  | 5 => 0x8f712ff2
  | 6 => 0x8f84877b
  | 7 => 0x91318b4c
  | 8 => 0x927a839c
  | 9 => 0x96e294b7
  | 10 => 0x9a0ac364
  | 11 => 0x9b13464d
  | 12 => 0x9c6db6dc
  | 13 => 0x9f208ce5
  | 14 => 0xa550559e
  | 15 => 0xa572d37c
  | _ => 0
def ch_5_b7 : Nat → Nat
  | 0 => 0xa95b8c6f
  | 1 => 0xaa9b5389
  | 2 => 0xab2507db
  | 3 => 0xac142108
  | 4 => 0xad1a0d32
  | 5 => 0xae6d575a
  | 6 => 0xb102676c
  | 7 => 0xb2528c91
  | 8 => 0xb2fdfa13
  | 9 => 0xb51286c1
  | 10 => 0xba9697f5
  | 11 => 0xbd0e86c7
  | 12 => 0xbf3a6981
  | 13 => 0xc02e5251
  | 14 => 0xc106f014
  | 15 => 0xc2c5a970
  | _ => 0
def ch_5_b8 : Nat → Nat
  | 0 => 0xc5edc213
  | 1 => 0xca0cadc8
  | 2 => 0xca8636eb
  | 3 => 0xcb5b9707
  | 4 => 0xcbf24c8d
  | 5 => 0xcd5c84ab
  | 6 => 0xd115da62
  | 7 => 0xd340060a
  | 8 => 0xd5f5ba4d
  | 9 => 0xd90d23c7
  | 10 => 0xd94e7810
  | 11 => 0xdeb73c3d
  | 12 => 0xe981b88e
  | 13 => 0xf3756ca3
  | 14 => 0xf55f9c3c
  | 15 => 0xf6b6962a
  | _ => 0
def ch_5_b9 : Nat → Nat
  | 0 => 0xf8ab9b81
  | 1 => 0xfbcb6dcb
  | 2 => 0xfd789cb4
  | 3 => 0xfff06a38
  | _ => 0
def ch_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_5_b0 (i % 16)
  | 1 => ch_5_b1 (i % 16)
  | 2 => ch_5_b2 (i % 16)
  | 3 => ch_5_b3 (i % 16)
  | 4 => ch_5_b4 (i % 16)
  | 5 => ch_5_b5 (i % 16)
  | 6 => ch_5_b6 (i % 16)
  | 7 => ch_5_b7 (i % 16)
  | 8 => ch_5_b8 (i % 16)
  | 9 => ch_5_b9 (i % 16)
  | _ => 0

def cv_5_b0 : Nat → Nat
  | 0 => 0x5010d209
  | 1 => 0x54402207
  | 2 => 0x4
  | 3 => 0
  | 4 => 0x3
  | 5 => 0x9
  | 6 => 0x50105209
  | 7 => 0x5010d209
  | 8 => 0x18453481303
  | 9 => 0x100103
  | 10 => 0x19151002303
  | 11 => 0
  | 12 => 0x54402203
  | 13 => 0x100104
  | 14 => 0x3
  | 15 => 0x50105209
  | _ => 0
def cv_5_b1 : Nat → Nat
  | 0 => 0x191520c5303
  | 1 => 0xa
  | 2 => 0x10d10a
  | 3 => 0x314c4207
  | 4 => 0x7
  | 5 => 0x2
  | 6 => 0x15151402303
  | 7 => 0x18021500303
  | 8 => 0x9
  | 9 => 0x100104
  | 10 => 0
  | 11 => 0x54402203
  | 12 => 0x2
  | 13 => 0
  | 14 => 0x1
  | 15 => 0x18032500303
  | _ => 0
def cv_5_b2 : Nat → Nat
  | 0 => 0x100104
  | 1 => 0x18031500304
  | 2 => 0x3
  | 3 => 0x100103
  | 4 => 0
  | 5 => 0x10d10a
  | 6 => 0x18810500303
  | 7 => 0x4
  | 8 => 0x500c5205
  | 9 => 0x5010d207
  | 10 => 0x100103
  | 11 => 0x18053485304
  | 12 => 0x50109204
  | 13 => 0x19152040303
  | 14 => 0x100105
  | 15 => 0x18032500303
  | _ => 0
def cv_5_b3 : Nat → Nat
  | 0 => 0x1
  | 1 => 0xa
  | 2 => 0x100103
  | 3 => 0x2
  | 4 => 0x2
  | 5 => 0x18d52002303
  | 6 => 0x54402207
  | 7 => 0x18953105303
  | 8 => 0x54402203
  | 9 => 0x100105
  | 10 => 0x81100
  | 11 => 0x3
  | 12 => 0
  | 13 => 0x9
  | 14 => 0x18031500304
  | 15 => 0x100107
  | _ => 0
def cv_5_b4 : Nat → Nat
  | 0 => 0x9
  | 1 => 0x54402203
  | 2 => 0xa
  | 3 => 0x18021500303
  | 4 => 0x7
  | 5 => 0x18042440303
  | 6 => 0x6
  | 7 => 0x500c5209
  | 8 => 0x18432485303
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0
  | 12 => 0xc0101
  | 13 => 0x15051081303
  | 14 => 0x85100
  | 15 => 0x191510c9303
  | _ => 0
def cv_5_b5 : Nat → Nat
  | 0 => 0x100104
  | 1 => 0x2
  | 2 => 0x400c0205
  | 3 => 0x1
  | 4 => 0x18032500304
  | 5 => 0x100104
  | 6 => 0x3
  | 7 => 0x54402204
  | 8 => 0x100104
  | 9 => 0x53105205
  | 10 => 0x54402204
  | 11 => 0x2
  | 12 => 0x14021481300
  | 13 => 0x18d52040303
  | 14 => 0x3
  | 15 => 0x53041205
  | _ => 0
def cv_5_b6 : Nat → Nat
  | 0 => 0x42441200
  | 1 => 0x18021500303
  | 2 => 0
  | 3 => 0x540c1203
  | 4 => 0x10d108
  | 5 => 0x6
  | 6 => 0x1
  | 7 => 0x54402203
  | 8 => 0x54402203
  | 9 => 0x2100
  | 10 => 0x3
  | 11 => 0x100103
  | 12 => 0x1
  | 13 => 0x1
  | 14 => 0x1
  | 15 => 0x4
  | _ => 0
def cv_5_b7 : Nat → Nat
  | 0 => 0
  | 1 => 0x19153002303
  | 2 => 0x544c4205
  | 3 => 0x18810500303
  | 4 => 0x18d21100303
  | 5 => 0x18954040303
  | 6 => 0x19100840303
  | 7 => 0x40040207
  | 8 => 0
  | 9 => 0
  | 10 => 0x544c4205
  | 11 => 0x9
  | 12 => 0
  | 13 => 0x32485200
  | 14 => 0
  | 15 => 0
  | _ => 0
def cv_5_b8 : Nat → Nat
  | 0 => 0
  | 1 => 0x18032440303
  | 2 => 0xc4107
  | 3 => 0x2
  | 4 => 0xa
  | 5 => 0x18032500304
  | 6 => 0
  | 7 => 0x4
  | 8 => 0x54402205
  | 9 => 0x2
  | 10 => 0xc9102
  | 11 => 0
  | 12 => 0
  | 13 => 0x191510c9303
  | 14 => 0
  | 15 => 0x1
  | _ => 0
def cv_5_b9 : Nat → Nat
  | 0 => 0xc0101
  | 1 => 0x100103
  | 2 => 0x18500900303
  | 3 => 0x1
  | _ => 0
def cv_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_5_b0 (i % 16)
  | 1 => cv_5_b1 (i % 16)
  | 2 => cv_5_b2 (i % 16)
  | 3 => cv_5_b3 (i % 16)
  | 4 => cv_5_b4 (i % 16)
  | 5 => cv_5_b5 (i % 16)
  | 6 => cv_5_b6 (i % 16)
  | 7 => cv_5_b7 (i % 16)
  | 8 => cv_5_b8 (i % 16)
  | 9 => cv_5_b9 (i % 16)
  | _ => 0

def ch_6_b0 : Nat → Nat
  | 0 => 0x5148d8
  | 1 => 0x6610b3
  | 2 => 0xfd20bf
  | 3 => 0x1766d81
  | 4 => 0x181477c
  | 5 => 0x183aeef
  | 6 => 0x18f91e4
  | 7 => 0x1d87ca3
  | 8 => 0x2210919
  | 9 => 0x2421151
  | 10 => 0x245bf83
  | 11 => 0x253480f
  | 12 => 0x2fe05be
  | 13 => 0x34547c7
  | 14 => 0x34f1506
  | 15 => 0x3b92f86
  | _ => 0
def ch_6_b1 : Nat → Nat
  | 0 => 0x43f6445
  | 1 => 0x479dfb4
  | 2 => 0x494925f
  | 3 => 0x4d67868
  | 4 => 0x4fa3321
  | 5 => 0x4fe3073
  | 6 => 0x52b2327
  | 7 => 0x544cdf6
  | 8 => 0x573298d
  | 9 => 0x59c7234
  | 10 => 0x5a60b08
  | 11 => 0x5a82a2b
  | 12 => 0x5e90f63
  | 13 => 0x614be9f
  | 14 => 0x630021d
  | 15 => 0x634e964
  | _ => 0
def ch_6_b2 : Nat → Nat
  | 0 => 0x69e0439
  | 1 => 0x6c6272f
  | 2 => 0x6ee887a
  | 3 => 0x7040e36
  | 4 => 0x7c8d1c2
  | 5 => 0x7ce1bcb
  | 6 => 0x7f8a018
  | 7 => 0x8161621
  | 8 => 0x82b9e3d
  | 9 => 0x8a9baad
  | 10 => 0x8f7f143
  | 11 => 0x91079ad
  | 12 => 0x9680218
  | 13 => 0x97e4be1
  | 14 => 0x98a34cd
  | 15 => 0x9f7460b
  | _ => 0
def ch_6_b3 : Nat → Nat
  | 0 => 0xaa55119
  | 1 => 0xacb8f62
  | 2 => 0xb64c070
  | 3 => 0xb9e8c08
  | 4 => 0xbac8394
  | 5 => 0xc12d1f9
  | 6 => 0xc1f09b3
  | 7 => 0xc7f8aac
  | 8 => 0xc932899
  | 9 => 0xcf7c80e
  | 10 => 0xd15d59f
  | 11 => 0xd17b2ad
  | 12 => 0xda00f69
  | 13 => 0xdccdd40
  | 14 => 0xe7b5b73
  | 15 => 0xec0b7fc
  | _ => 0
def ch_6_b4 : Nat → Nat
  | 0 => 0xed48efb
  | 1 => 0xf0a2ca1
  | 2 => 0xf39231c
  | 3 => 0xf39a9d2
  | 4 => 0xf97d241
  | 5 => 0xfdf85b1
  | 6 => 0xff5943c
  | 7 => 0x10293962
  | 8 => 0x119a2057
  | 9 => 0x11a97e74
  | 10 => 0x1264f2e0
  | 11 => 0x134ffb8f
  | 12 => 0x13b49226
  | 13 => 0x1412607a
  | 14 => 0x14b1065b
  | 15 => 0x15303b88
  | _ => 0
def ch_6_b5 : Nat → Nat
  | 0 => 0x159b56a6
  | 1 => 0x164e2115
  | 2 => 0x16697583
  | 3 => 0x168319a4
  | 4 => 0x170095b5
  | 5 => 0x17340f39
  | 6 => 0x178e4e9e
  | 7 => 0x17d4e3d5
  | 8 => 0x17d900ce
  | 9 => 0x17e17fa4
  | 10 => 0x185e1bcc
  | 11 => 0x1937c605
  | 12 => 0x196926bf
  | 13 => 0x19728323
  | 14 => 0x19dee4d4
  | 15 => 0x1a06ea8c
  | _ => 0
def ch_6_b6 : Nat → Nat
  | 0 => 0x1a0f52ac
  | 1 => 0x1a7cb64b
  | 2 => 0x1aa2be9c
  | 3 => 0x1ae4f2fc
  | 4 => 0x1b8989a6
  | 5 => 0x1bdb1f34
  | 6 => 0x1c166f5f
  | 7 => 0x1c393245
  | 8 => 0x1c468f0a
  | 9 => 0x1c9989fe
  | 10 => 0x1cc648b2
  | 11 => 0x1cfd4470
  | 12 => 0x1d1011b4
  | 13 => 0x1d134ea1
  | 14 => 0x1d755067
  | 15 => 0x1d81693e
  | _ => 0
def ch_6_b7 : Nat → Nat
  | 0 => 0x1d9ebe2f
  | 1 => 0x1db9edd3
  | 2 => 0x1dd645d5
  | 3 => 0x1df565bf
  | 4 => 0x1f9f0665
  | 5 => 0x1fa102d0
  | 6 => 0x1fd17d59
  | 7 => 0x1fea4f22
  | 8 => 0x1ff483da
  | 9 => 0x2008213a
  | 10 => 0x201f4edd
  | 11 => 0x20860ddd
  | 12 => 0x2087c70b
  | 13 => 0x212acd6b
  | 14 => 0x213b8299
  | 15 => 0x213fea01
  | _ => 0
def ch_6_b8 : Nat → Nat
  | 0 => 0x21775179
  | 1 => 0x2265f744
  | 2 => 0x22804cc5
  | 3 => 0x22892593
  | 4 => 0x229631f6
  | 5 => 0x22afc1f5
  | 6 => 0x22cf3d0a
  | 7 => 0x22d1e200
  | 8 => 0x23777eea
  | 9 => 0x2422aaa3
  | 10 => 0x242a74e0
  | 11 => 0x243d8f62
  | 12 => 0x24653b3f
  | 13 => 0x24a09ccb
  | 14 => 0x254f9c34
  | 15 => 0x25720095
  | _ => 0
def ch_6_b9 : Nat → Nat
  | 0 => 0x25c92d88
  | 1 => 0x25dcc7ce
  | 2 => 0x263223d3
  | 3 => 0x26804281
  | 4 => 0x26e898b5
  | 5 => 0x2732250a
  | 6 => 0x27bfaf05
  | 7 => 0x27d6774d
  | 8 => 0x2837ec82
  | 9 => 0x2846f408
  | 10 => 0x289b7f93
  | 11 => 0x28d62a62
  | 12 => 0x28f2496d
  | 13 => 0x28f8e7e6
  | 14 => 0x291bc8c3
  | 15 => 0x293e105d
  | _ => 0
def ch_6_b10 : Nat → Nat
  | 0 => 0x29c9cb49
  | 1 => 0x29e1a5d6
  | 2 => 0x29e31ab9
  | 3 => 0x2a660cc1
  | 4 => 0x2aa8dd79
  | 5 => 0x2b139b75
  | 6 => 0x2b170a3d
  | 7 => 0x2b343acd
  | 8 => 0x2b55b714
  | 9 => 0x2b68f2ff
  | 10 => 0x2bfc8b3d
  | 11 => 0x2c5e54df
  | 12 => 0x2ca651be
  | 13 => 0x2cd9d1a8
  | 14 => 0x2ceb381e
  | 15 => 0x2cf45da3
  | _ => 0
def ch_6_b11 : Nat → Nat
  | 0 => 0x2cf97cf3
  | 1 => 0x2cfda151
  | 2 => 0x2d1399f1
  | 3 => 0x2d1e106a
  | 4 => 0x2d7eac95
  | 5 => 0x2e1ea0e3
  | 6 => 0x2e570136
  | 7 => 0x2e7449d8
  | 8 => 0x2edd7aa8
  | 9 => 0x2ee11b4d
  | 10 => 0x2f27ccae
  | 11 => 0x2f52df4e
  | 12 => 0x2f5c210d
  | 13 => 0x302a880b
  | 14 => 0x30532977
  | 15 => 0x3071a999
  | _ => 0
def ch_6_b12 : Nat → Nat
  | 0 => 0x3092a0e2
  | 1 => 0x3098c381
  | 2 => 0x30f3a871
  | 3 => 0x313f00d6
  | 4 => 0x32008a29
  | 5 => 0x329818b0
  | 6 => 0x3376f899
  | 7 => 0x33bbb402
  | 8 => 0x33c0d8fd
  | 9 => 0x33d8322e
  | 10 => 0x33e91023
  | 11 => 0x33f8bf98
  | 12 => 0x3408359e
  | 13 => 0x3462b55c
  | 14 => 0x34779434
  | 15 => 0x34cfa5e0
  | _ => 0
def ch_6_b13 : Nat → Nat
  | 0 => 0x34d143a2
  | 1 => 0x34d1c21a
  | 2 => 0x34d65942
  | 3 => 0x353dab28
  | 4 => 0x35660ea4
  | 5 => 0x35823129
  | 6 => 0x35895b04
  | 7 => 0x358f846f
  | 8 => 0x35b913e8
  | 9 => 0x362a4120
  | 10 => 0x364f2538
  | 11 => 0x3664453f
  | 12 => 0x37223166
  | 13 => 0x37c61102
  | 14 => 0x380acf45
  | 15 => 0x381d549c
  | _ => 0
def ch_6_b14 : Nat → Nat
  | 0 => 0x3839e430
  | 1 => 0x384577a0
  | 2 => 0x38495668
  | 3 => 0x38fdb8ca
  | 4 => 0x3924d043
  | 5 => 0x397b55ce
  | 6 => 0x39a6d15b
  | 7 => 0x3a537293
  | 8 => 0x3aa265f2
  | 9 => 0x3ac456db
  | 10 => 0x3aefc9ab
  | 11 => 0x3aefec36
  | 12 => 0x3b3a508c
  | 13 => 0x3c7eb0e9
  | 14 => 0x3cbdbb51
  | 15 => 0x3d32d040
  | _ => 0
def ch_6_b15 : Nat → Nat
  | 0 => 0x3d5e8646
  | 1 => 0x3d699338
  | 2 => 0x3da22b0c
  | 3 => 0x3ded95d9
  | 4 => 0x3df6acf9
  | 5 => 0x3e4e51b3
  | 6 => 0x3e51fe3b
  | 7 => 0x3e66eb7f
  | 8 => 0x3ef2c930
  | 9 => 0x3f1dbdaf
  | 10 => 0x3fda785c
  | 11 => 0x40623338
  | 12 => 0x4103ace2
  | 13 => 0x41b76904
  | 14 => 0x41deef1b
  | 15 => 0x422a1c6e
  | _ => 0
def ch_6_b16 : Nat → Nat
  | 0 => 0x42a9b9ef
  | 1 => 0x42f71558
  | 2 => 0x43d387b5
  | 3 => 0x43f41d39
  | 4 => 0x442c5ec6
  | 5 => 0x444e1891
  | 6 => 0x448b5842
  | 7 => 0x44a4cfb4
  | 8 => 0x451f4596
  | 9 => 0x4559b20f
  | 10 => 0x4579fb48
  | 11 => 0x4621c469
  | 12 => 0x46511ea1
  | 13 => 0x466028f5
  | 14 => 0x47623978
  | 15 => 0x4888c8ab
  | _ => 0
def ch_6_b17 : Nat → Nat
  | 0 => 0x4938d519
  | 1 => 0x49731863
  | 2 => 0x498aeb90
  | 3 => 0x49d837ae
  | 4 => 0x4a4cd7ba
  | 5 => 0x4a6005a6
  | 6 => 0x4a9fd2df
  | 7 => 0x4b341487
  | 8 => 0x4bf56a3a
  | 9 => 0x4c1ff752
  | 10 => 0x4c35789e
  | 11 => 0x4c3bfec7
  | 12 => 0x4c8b8f13
  | 13 => 0x4d3ffb12
  | 14 => 0x4d99bc76
  | 15 => 0x4de1bf62
  | _ => 0
def ch_6_b18 : Nat → Nat
  | 0 => 0x4e162c9e
  | 1 => 0x4e31041e
  | 2 => 0x4e407643
  | 3 => 0x4ecd1a17
  | 4 => 0x4f230810
  | 5 => 0x4f36afeb
  | 6 => 0x4f5c9da6
  | 7 => 0x4fc4320d
  | 8 => 0x5051ca7b
  | 9 => 0x508bf315
  | 10 => 0x509f8ca3
  | 11 => 0x50ebe3bd
  | 12 => 0x512fe88d
  | 13 => 0x515b0c33
  | 14 => 0x51cea8ce
  | 15 => 0x520a8f83
  | _ => 0
def ch_6_b19 : Nat → Nat
  | 0 => 0x521859bc
  | 1 => 0x522f6d7b
  | 2 => 0x524746bc
  | 3 => 0x52685bad
  | 4 => 0x5268f4d0
  | 5 => 0x52849067
  | 6 => 0x52b23514
  | 7 => 0x52d861ad
  | 8 => 0x52dd190c
  | 9 => 0x53272c7c
  | 10 => 0x537f76e6
  | 11 => 0x53ac3065
  | 12 => 0x541b1969
  | 13 => 0x542a9fec
  | 14 => 0x54465654
  | 15 => 0x54acc0f0
  | _ => 0
def ch_6_b20 : Nat → Nat
  | 0 => 0x5567461a
  | 1 => 0x55dcb79c
  | 2 => 0x55e2aca6
  | 3 => 0x55e7a0d6
  | 4 => 0x5627d852
  | 5 => 0x5635215f
  | 6 => 0x56381351
  | 7 => 0x5679d043
  | 8 => 0x568b2482
  | 9 => 0x569ced41
  | 10 => 0x56d3c255
  | 11 => 0x56f7ef68
  | 12 => 0x5745e0fb
  | 13 => 0x581d1f79
  | 14 => 0x5837cd81
  | 15 => 0x583bc621
  | _ => 0
def ch_6_b21 : Nat → Nat
  | 0 => 0x589d8714
  | 1 => 0x58a40ae1
  | 2 => 0x58c71851
  | 3 => 0x58f9f4ac
  | 4 => 0x594b8920
  | 5 => 0x59716586
  | 6 => 0x598f6cca
  | 7 => 0x59cc583a
  | 8 => 0x59d97c23
  | 9 => 0x59f313b8
  | 10 => 0x5a3cffa5
  | 11 => 0x5a799ce8
  | 12 => 0x5accf53e
  | 13 => 0x5b791fcb
  | 14 => 0x5bd2e168
  | 15 => 0x5c03fa10
  | _ => 0
def ch_6_b22 : Nat → Nat
  | 0 => 0x5c7579a9
  | 1 => 0x5c8e9f34
  | 2 => 0x5d017f51
  | 3 => 0x5d03b9ec
  | 4 => 0x5db7a25f
  | 5 => 0x5dfc82eb
  | 6 => 0x5e2767d5
  | 7 => 0x5e6ca64b
  | 8 => 0x5edc7e45
  | 9 => 0x5f183769
  | 10 => 0x5f3c4a0f
  | 11 => 0x5f46862c
  | 12 => 0x5f4c913f
  | 13 => 0x5f6cc475
  | 14 => 0x5f71e0a6
  | 15 => 0x5fa2262d
  | _ => 0
def ch_6_b23 : Nat → Nat
  | 0 => 0x5faaa432
  | 1 => 0x5fc8c009
  | 2 => 0x5fd527f1
  | 3 => 0x603da032
  | 4 => 0x608a602b
  | 5 => 0x60ad9e0d
  | 6 => 0x60c8f9b3
  | 7 => 0x60cfe67b
  | 8 => 0x61145d0d
  | 9 => 0x6187c7f9
  | 10 => 0x61959ca0
  | 11 => 0x61bfce04
  | 12 => 0x61db2acb
  | 13 => 0x6244525a
  | 14 => 0x62709a8d
  | 15 => 0x628562b1
  | _ => 0
def ch_6_b24 : Nat → Nat
  | 0 => 0x62a89ff7
  | 1 => 0x63274522
  | 2 => 0x64127297
  | 3 => 0x6456da70
  | 4 => 0x649fdc34
  | 5 => 0x64ab0964
  | 6 => 0x64d9641d
  | 7 => 0x6575a416
  | 8 => 0x65819eda
  | 9 => 0x65dc67c3
  | 10 => 0x65ed81a4
  | 11 => 0x664a2e4d
  | 12 => 0x66aa1813
  | 13 => 0x66e4cb6d
  | 14 => 0x67954cdf
  | 15 => 0x6798fb28
  | _ => 0
def ch_6_b25 : Nat → Nat
  | 0 => 0x679b211f
  | 1 => 0x686021f6
  | 2 => 0x689eda76
  | 3 => 0x68e6a22a
  | 4 => 0x6986998d
  | 5 => 0x69904ec9
  | 6 => 0x69fccf44
  | 7 => 0x6a7ef1cf
  | 8 => 0x6ab0f7fc
  | 9 => 0x6ad125e1
  | 10 => 0x6afb3f02
  | 11 => 0x6ba70ca7
  | 12 => 0x6be1a760
  | 13 => 0x6cd17850
  | 14 => 0x6ce2ddcd
  | 15 => 0x6d25116d
  | _ => 0
def ch_6_b26 : Nat → Nat
  | 0 => 0x6d3049b7
  | 1 => 0x6d31e8ae
  | 2 => 0x6dc7f969
  | 3 => 0x6df38418
  | 4 => 0x6f1719c3
  | 5 => 0x6fa49e96
  | 6 => 0x6fd3bb1e
  | 7 => 0x6ff14a9a
  | 8 => 0x701f7d85
  | 9 => 0x704b1802
  | 10 => 0x706fc19e
  | 11 => 0x70787e86
  | 12 => 0x70863c85
  | 13 => 0x71155ac4
  | 14 => 0x711b87ca
  | 15 => 0x71711e6f
  | _ => 0
def ch_6_b27 : Nat → Nat
  | 0 => 0x719e7983
  | 1 => 0x71b8b9ee
  | 2 => 0x71c45d7b
  | 3 => 0x71c5b78b
  | 4 => 0x72285f1a
  | 5 => 0x7228d28e
  | 6 => 0x7233e9a8
  | 7 => 0x72b04c03
  | 8 => 0x72c6c33e
  | 9 => 0x7334bc72
  | 10 => 0x7394312f
  | 11 => 0x739c80e8
  | 12 => 0x73d2f705
  | 13 => 0x7404923d
  | 14 => 0x741f8767
  | 15 => 0x74c6a80d
  | _ => 0
def ch_6_b28 : Nat → Nat
  | 0 => 0x7559b662
  | 1 => 0x758797c0
  | 2 => 0x766a83c4
  | 3 => 0x7758d2ca
  | 4 => 0x7775db74
  | 5 => 0x77c76e4b
  | 6 => 0x77d667db
  | 7 => 0x7806e964
  | 8 => 0x7832c40c
  | 9 => 0x78b87276
  | 10 => 0x78b94480
  | 11 => 0x7910669b
  | 12 => 0x797ec6d1
  | 13 => 0x799d3476
  | 14 => 0x79d867e4
  | 15 => 0x79f15f8f
  | _ => 0
def ch_6_b29 : Nat → Nat
  | 0 => 0x7a2c2983
  | 1 => 0x7a512083
  | 2 => 0x7ac9b1e8
  | 3 => 0x7b75fa40
  | 4 => 0x7b8f5f29
  | 5 => 0x7b8fc70f
  | 6 => 0x7bdab78e
  | 7 => 0x7c926686
  | 8 => 0x7d15484b
  | 9 => 0x7d249d9d
  | 10 => 0x7d6f894a
  | 11 => 0x7da27d9b
  | 12 => 0x7debcb25
  | 13 => 0x7e6b005c
  | 14 => 0x7fcbaa0b
  | 15 => 0x8001c55c
  | _ => 0
def ch_6_b30 : Nat → Nat
  | 0 => 0x80245b57
  | 1 => 0x816628e0
  | 2 => 0x8167be34
  | 3 => 0x8168cc8a
  | 4 => 0x82843189
  | 5 => 0x8302b3d6
  | 6 => 0x8333daec
  | 7 => 0x8392ebcb
  | 8 => 0x83b377ea
  | 9 => 0x84310318
  | 10 => 0x84dd20f1
  | 11 => 0x85cf5b43
  | 12 => 0x85d3babe
  | 13 => 0x864f2f86
  | 14 => 0x86709f75
  | 15 => 0x867da418
  | _ => 0
def ch_6_b31 : Nat → Nat
  | 0 => 0x869bf27c
  | 1 => 0x87597209
  | 2 => 0x87886c4b
  | 3 => 0x882cf08b
  | 4 => 0x88ed27e2
  | 5 => 0x89cccd32
  | 6 => 0x89f3be17
  | 7 => 0x8aaa1a03
  | 8 => 0x8ac154b6
  | 9 => 0x8b6a2f16
  | 10 => 0x8b92ef8f
  | 11 => 0x8b9401a4
  | 12 => 0x8ce218a5
  | 13 => 0x8d81b37d
  | 14 => 0x8d92cc10
  | 15 => 0x8e7da694
  | _ => 0
def ch_6_b32 : Nat → Nat
  | 0 => 0x8f95f269
  | 1 => 0x90409dbe
  | 2 => 0x9105b2ca
  | 3 => 0x92194670
  | 4 => 0x92b0f156
  | 5 => 0x93247f63
  | 6 => 0x93fff13f
  | 7 => 0x9400e2b0
  | 8 => 0x9486a72a
  | 9 => 0x94d4a8c7
  | 10 => 0x960f766f
  | 11 => 0x9635ae23
  | 12 => 0x96554fc5
  | 13 => 0x9659f5eb
  | 14 => 0x967edfc8
  | 15 => 0x96e8157a
  | _ => 0
def ch_6_b33 : Nat → Nat
  | 0 => 0x9724c77e
  | 1 => 0x97984a6b
  | 2 => 0x98b5e8a7
  | 3 => 0x993ef4b5
  | 4 => 0x9a394b46
  | 5 => 0x9a557ea4
  | 6 => 0x9a77817f
  | 7 => 0x9b83e352
  | 8 => 0x9bab3d6d
  | 9 => 0x9bc62310
  | 10 => 0x9c8ac020
  | 11 => 0x9ca6bdbc
  | 12 => 0x9d0f1b60
  | 13 => 0x9d67231c
  | 14 => 0x9ded7094
  | 15 => 0x9e7211cb
  | _ => 0
def ch_6_b34 : Nat → Nat
  | 0 => 0x9f2debc7
  | 1 => 0x9f67cab9
  | 2 => 0x9f7cd203
  | 3 => 0x9fc62d64
  | 4 => 0x9ff9b30e
  | 5 => 0xa0969f4d
  | 6 => 0xa0c38f0a
  | 7 => 0xa0e18795
  | 8 => 0xa1e53f60
  | 9 => 0xa1ffb7f3
  | 10 => 0xa25c45d6
  | 11 => 0xa28f0346
  | 12 => 0xa296fa28
  | 13 => 0xa3243ac7
  | 14 => 0xa33be304
  | 15 => 0xa4234630
  | _ => 0
def ch_6_b35 : Nat → Nat
  | 0 => 0xa468f3e0
  | 1 => 0xa4bc745b
  | 2 => 0xa54349f0
  | 3 => 0xa5a720b7
  | 4 => 0xa5bed7a8
  | 5 => 0xa6768364
  | 6 => 0xa6877131
  | 7 => 0xa6bf7766
  | 8 => 0xa6ff0d79
  | 9 => 0xa74f2cc8
  | 10 => 0xa7646fb7
  | 11 => 0xa765494b
  | 12 => 0xa76b4f4d
  | 13 => 0xa77db8c7
  | 14 => 0xa7ba5f54
  | 15 => 0xa86c13e6
  | _ => 0
def ch_6_b36 : Nat → Nat
  | 0 => 0xa8909481
  | 1 => 0xa8a83ea4
  | 2 => 0xa8e68456
  | 3 => 0xa97834fd
  | 4 => 0xaa6baa8b
  | 5 => 0xaaa40444
  | 6 => 0xab42051e
  | 7 => 0xab6a6e98
  | 8 => 0xabae6199
  | 9 => 0xabb013c5
  | 10 => 0xac142108
  | 11 => 0xad05f863
  | 12 => 0xad09eef0
  | 13 => 0xadce3011
  | 14 => 0xadf72673
  | 15 => 0xae5de573
  | _ => 0
def ch_6_b37 : Nat → Nat
  | 0 => 0xaea6d975
  | 1 => 0xaf52b15c
  | 2 => 0xb0049811
  | 3 => 0xb03b1c5f
  | 4 => 0xb07cd920
  | 5 => 0xb0b491bd
  | 6 => 0xb156003f
  | 7 => 0xb1aef003
  | 8 => 0xb275c1e6
  | 9 => 0xb34b2de9
  | 10 => 0xb3667e10
  | 11 => 0xb3a35e02
  | 12 => 0xb40748ee
  | 13 => 0xb4ddd1df
  | 14 => 0xb533f09f
  | 15 => 0xb54ed320
  | _ => 0
def ch_6_b38 : Nat → Nat
  | 0 => 0xb57ac8ad
  | 1 => 0xb5b59220
  | 2 => 0xb6231270
  | 3 => 0xb6b63327
  | 4 => 0xb6cf96be
  | 5 => 0xb6d1401d
  | 6 => 0xb73c8f19
  | 7 => 0xb749d50a
  | 8 => 0xb79bd4de
  | 9 => 0xb7ec80c0
  | 10 => 0xb85692fb
  | 11 => 0xb8b35e4e
  | 12 => 0xb9357910
  | 13 => 0xb9e5b3fa
  | 14 => 0xba40554e
  | 15 => 0xba47a138
  | _ => 0
def ch_6_b39 : Nat → Nat
  | 0 => 0xbb067030
  | 1 => 0xbb5f66ff
  | 2 => 0xbb96ff30
  | 3 => 0xbbaadf54
  | 4 => 0xbbf296b1
  | 5 => 0xbc8b9d4c
  | 6 => 0xbce8c5d2
  | 7 => 0xbd9807c8
  | 8 => 0xbdbc8780
  | 9 => 0xbdc6d253
  | 10 => 0xbe16890e
  | 11 => 0xbe766b2c
  | 12 => 0xbead66f1
  | 13 => 0xc0234e78
  | 14 => 0xc08bbe84
  | 15 => 0xc0a94172
  | _ => 0
def ch_6_b40 : Nat → Nat
  | 0 => 0xc0aefa8c
  | 1 => 0xc0e82d6a
  | 2 => 0xc1984679
  | 3 => 0xc1f7f2dc
  | 4 => 0xc354292e
  | 5 => 0xc3a48965
  | 6 => 0xc445d3a9
  | 7 => 0xc4f17c22
  | 8 => 0xc52e1fb3
  | 9 => 0xc543cef9
  | 10 => 0xc631c44c
  | 11 => 0xc6584d51
  | 12 => 0xc6d99631
  | 13 => 0xc6da70ac
  | 14 => 0xc6e85493
  | 15 => 0xc6fe3e7c
  | _ => 0
def ch_6_b41 : Nat → Nat
  | 0 => 0xc8314ce3
  | 1 => 0xc87ec0ba
  | 2 => 0xc949a14a
  | 3 => 0xc98c711b
  | 4 => 0xc9fd1b09
  | 5 => 0xca17292d
  | 6 => 0xca2c216c
  | 7 => 0xcc01df98
  | 8 => 0xcc272602
  | 9 => 0xcc2cde3d
  | 10 => 0xcd197cd1
  | 11 => 0xcd3ae17a
  | 12 => 0xcd4803e3
  | 13 => 0xcd5a4134
  | 14 => 0xcdc8ba32
  | 15 => 0xced1b316
  | _ => 0
def ch_6_b42 : Nat → Nat
  | 0 => 0xcf19108f
  | 1 => 0xd03db7ca
  | 2 => 0xd0631327
  | 3 => 0xd0f3126d
  | 4 => 0xd1195ad0
  | 5 => 0xd17fd6a4
  | 6 => 0xd215ff26
  | 7 => 0xd2c07953
  | 8 => 0xd2c8a743
  | 9 => 0xd34cb817
  | 10 => 0xd4bf2407
  | 11 => 0xd5477b7e
  | 12 => 0xd59f3e98
  | 13 => 0xd7bd1fcc
  | 14 => 0xd7bd5ce0
  | 15 => 0xd80bf947
  | _ => 0
def ch_6_b43 : Nat → Nat
  | 0 => 0xd8bf10e2
  | 1 => 0xd8cd963c
  | 2 => 0xd923af16
  | 3 => 0xd9a1d8aa
  | 4 => 0xda6c3fcb
  | 5 => 0xdad3c4a1
  | 6 => 0xdd82a33b
  | 7 => 0xdd8c3591
  | 8 => 0xe057fc0c
  | 9 => 0xe07fd6ac
  | 10 => 0xe08a5211
  | 11 => 0xe0953493
  | 12 => 0xe0a773f2
  | 13 => 0xe0b7f111
  | 14 => 0xe1469dde
  | 15 => 0xe1de2ce3
  | _ => 0
def ch_6_b44 : Nat → Nat
  | 0 => 0xe24c8d19
  | 1 => 0xe25821fc
  | 2 => 0xe3963e6d
  | 3 => 0xe4a07e89
  | 4 => 0xe4db98e8
  | 5 => 0xe5b41e25
  | 6 => 0xe61f9a0a
  | 7 => 0xe64e9498
  | 8 => 0xe67043e3
  | 9 => 0xe83107c0
  | 10 => 0xe96d3b16
  | 11 => 0xea1888bb
  | 12 => 0xea33ef28
  | 13 => 0xea3633c6
  | 14 => 0xeb1a9bc8
  | 15 => 0xeb538ed2
  | _ => 0
def ch_6_b45 : Nat → Nat
  | 0 => 0xec01a134
  | 1 => 0xec880964
  | 2 => 0xed2ab9fe
  | 3 => 0xedbff17f
  | 4 => 0xee12c54d
  | 5 => 0xee82c328
  | 6 => 0xef95be8d
  | 7 => 0xf0251865
  | 8 => 0xf115b5b9
  | 9 => 0xf153f5cf
  | 10 => 0xf1e257c1
  | 11 => 0xf24318b0
  | 12 => 0xf276b0db
  | 13 => 0xf28a4bc5
  | 14 => 0xf2ab5983
  | 15 => 0xf2abe031
  | _ => 0
def ch_6_b46 : Nat → Nat
  | 0 => 0xf3754450
  | 1 => 0xf3756ca3
  | 2 => 0xf52ebca3
  | 3 => 0xf56a71fa
  | 4 => 0xf6b5bc52
  | 5 => 0xf7c56fda
  | 6 => 0xf85b0967
  | 7 => 0xf8f99c2b
  | 8 => 0xf9d13934
  | 9 => 0xf9ee6814
  | 10 => 0xfb2be108
  | 11 => 0xfcb0afc1
  | 12 => 0xfe365f61
  | 13 => 0xfe9d1e61
  | 14 => 0xff0d80a2
  | 15 => 0xff2f57c2
  | _ => 0
def ch_6 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_6_b0 (i % 16)
  | 1 => ch_6_b1 (i % 16)
  | 2 => ch_6_b2 (i % 16)
  | 3 => ch_6_b3 (i % 16)
  | 4 => ch_6_b4 (i % 16)
  | 5 => ch_6_b5 (i % 16)
  | 6 => ch_6_b6 (i % 16)
  | 7 => ch_6_b7 (i % 16)
  | 8 => ch_6_b8 (i % 16)
  | 9 => ch_6_b9 (i % 16)
  | 10 => ch_6_b10 (i % 16)
  | 11 => ch_6_b11 (i % 16)
  | 12 => ch_6_b12 (i % 16)
  | 13 => ch_6_b13 (i % 16)
  | 14 => ch_6_b14 (i % 16)
  | 15 => ch_6_b15 (i % 16)
  | 16 => ch_6_b16 (i % 16)
  | 17 => ch_6_b17 (i % 16)
  | 18 => ch_6_b18 (i % 16)
  | 19 => ch_6_b19 (i % 16)
  | 20 => ch_6_b20 (i % 16)
  | 21 => ch_6_b21 (i % 16)
  | 22 => ch_6_b22 (i % 16)
  | 23 => ch_6_b23 (i % 16)
  | 24 => ch_6_b24 (i % 16)
  | 25 => ch_6_b25 (i % 16)
  | 26 => ch_6_b26 (i % 16)
  | 27 => ch_6_b27 (i % 16)
  | 28 => ch_6_b28 (i % 16)
  | 29 => ch_6_b29 (i % 16)
  | 30 => ch_6_b30 (i % 16)
  | 31 => ch_6_b31 (i % 16)
  | 32 => ch_6_b32 (i % 16)
  | 33 => ch_6_b33 (i % 16)
  | 34 => ch_6_b34 (i % 16)
  | 35 => ch_6_b35 (i % 16)
  | 36 => ch_6_b36 (i % 16)
  | 37 => ch_6_b37 (i % 16)
  | 38 => ch_6_b38 (i % 16)
  | 39 => ch_6_b39 (i % 16)
  | 40 => ch_6_b40 (i % 16)
  | 41 => ch_6_b41 (i % 16)
  | 42 => ch_6_b42 (i % 16)
  | 43 => ch_6_b43 (i % 16)
  | 44 => ch_6_b44 (i % 16)
  | 45 => ch_6_b45 (i % 16)
  | 46 => ch_6_b46 (i % 16)
  | _ => 0

def cv_6_b0 : Nat → Nat
  | 0 => 0x2100
  | 1 => 0x40040203
  | 2 => 0x1802200
  | 3 => 0x9
  | 4 => 0x10d103
  | 5 => 0x54041203
  | 6 => 0x40107
  | 7 => 0x1
  | 8 => 0x2
  | 9 => 0
  | 10 => 0xa
  | 11 => 0x32480203
  | 12 => 0x434c9203
  | 13 => 0x50006203
  | 14 => 0
  | 15 => 0x7
  | _ => 0
def cv_6_b1 : Nat → Nat
  | 0 => 0x8
  | 1 => 0x8
  | 2 => 0x100103
  | 3 => 0x1
  | 4 => 0x100103
  | 5 => 0xc1100
  | 6 => 0x6109
  | 7 => 0x52402203
  | 8 => 0x2105
  | 9 => 0xa
  | 10 => 0xa103
  | 11 => 0x2
  | 12 => 0x3900204
  | 13 => 0x510c9203
  | 14 => 0x5
  | 15 => 0x100103
  | _ => 0
def cv_6_b2 : Nat → Nat
  | 0 => 0x40002203
  | 1 => 0xc4107
  | 2 => 0x400c9200
  | 3 => 0xa
  | 4 => 0x8
  | 5 => 0x2
  | 6 => 0x7
  | 7 => 0xa103
  | 8 => 0x3
  | 9 => 0x1
  | 10 => 0x4
  | 11 => 0x1
  | 12 => 0x1
  | 13 => 0x10d105
  | 14 => 0x2
  | 15 => 0x5
  | _ => 0
def cv_6_b3 : Nat → Nat
  | 0 => 0x2100
  | 1 => 0x1
  | 2 => 0x52041203
  | 3 => 0xc5109
  | 4 => 0x40105
  | 5 => 0x9
  | 6 => 0x2
  | 7 => 0x5010d209
  | 8 => 0x5
  | 9 => 0x1900204
  | 10 => 0xa
  | 11 => 0x2107
  | 12 => 0x50109203
  | 13 => 0
  | 14 => 0x9
  | 15 => 0x40040205
  | _ => 0
def cv_6_b4 : Nat → Nat
  | 0 => 0x54402203
  | 1 => 0xe109
  | 2 => 0x3
  | 3 => 0x85104
  | 4 => 0
  | 5 => 0
  | 6 => 0x40041204
  | 7 => 0x105109
  | 8 => 0x3
  | 9 => 0x100107
  | 10 => 0x100105
  | 11 => 0x7
  | 12 => 0x7
  | 13 => 0x434c9203
  | 14 => 0
  | 15 => 0x53500203
  | _ => 0
def cv_6_b5 : Nat → Nat
  | 0 => 0x51002203
  | 1 => 0xc9104
  | 2 => 0x500c5205
  | 3 => 0x544c4203
  | 4 => 0xe109
  | 5 => 0x2
  | 6 => 0x51002203
  | 7 => 0x40002203
  | 8 => 0x7
  | 9 => 0x2
  | 10 => 0x2109
  | 11 => 0xc9104
  | 12 => 0x2103
  | 13 => 0x51081203
  | 14 => 0x2
  | 15 => 0x510c1203
  | _ => 0
def cv_6_b6 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x3
  | 2 => 0x5010d207
  | 3 => 0x41402200
  | 4 => 0x40103
  | 5 => 0x3
  | 6 => 0x6
  | 7 => 0x8
  | 8 => 0x10d109
  | 9 => 0x500c9204
  | 10 => 0x3
  | 11 => 0x2
  | 12 => 0x54402203
  | 13 => 0x2
  | 14 => 0x5
  | 15 => 0
  | _ => 0
def cv_6_b7 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x2
  | 2 => 0x8
  | 3 => 0x50012203
  | 4 => 0x54402203
  | 5 => 0x10d109
  | 6 => 0x540c1205
  | 7 => 0x53402203
  | 8 => 0x8
  | 9 => 0x54402203
  | 10 => 0x1
  | 11 => 0x1
  | 12 => 0x2
  | 13 => 0xa
  | 14 => 0x6
  | 15 => 0x53484203
  | _ => 0
def cv_6_b8 : Nat → Nat
  | 0 => 0x51402203
  | 1 => 0xe104
  | 2 => 0x3
  | 3 => 0x5110d207
  | 4 => 0x400c1203
  | 5 => 0x2107
  | 6 => 0x100105
  | 7 => 0x324c5203
  | 8 => 0x41100
  | 9 => 0x105105
  | 10 => 0xc1103
  | 11 => 0
  | 12 => 0x100107
  | 13 => 0x1
  | 14 => 0xe104
  | 15 => 0x524c4203
  | _ => 0
def cv_6_b9 : Nat → Nat
  | 0 => 0x53041209
  | 1 => 0x50012203
  | 2 => 0x109104
  | 3 => 0xc9103
  | 4 => 0x100105
  | 5 => 0x21441200
  | 6 => 0x10d107
  | 7 => 0x8
  | 8 => 0
  | 9 => 0x54402205
  | 10 => 0x6
  | 11 => 0x2
  | 12 => 0x2
  | 13 => 0x2103
  | 14 => 0x109104
  | 15 => 0x101107
  | _ => 0
def cv_6_b10 : Nat → Nat
  | 0 => 0x6105
  | 1 => 0
  | 2 => 0x8
  | 3 => 0x54402203
  | 4 => 0x4881200
  | 5 => 0x54402207
  | 6 => 0x10d10a
  | 7 => 0x8
  | 8 => 0x3
  | 9 => 0x2103
  | 10 => 0x100105
  | 11 => 0x6104
  | 12 => 0x3
  | 13 => 0x53402203
  | 14 => 0x52440203
  | 15 => 0x5100e203
  | _ => 0
def cv_6_b11 : Nat → Nat
  | 0 => 0xa100
  | 1 => 0x50484203
  | 2 => 0x51101203
  | 3 => 0x10d107
  | 4 => 0x4802203
  | 5 => 0
  | 6 => 0x4
  | 7 => 0x7
  | 8 => 0x51101203
  | 9 => 0x7
  | 10 => 0x7
  | 11 => 0xc1107
  | 12 => 0x41104
  | 13 => 0xc4107
  | 14 => 0x2
  | 15 => 0x54402205
  | _ => 0
def cv_6_b12 : Nat → Nat
  | 0 => 0x5840203
  | 1 => 0x2
  | 2 => 0x5881203
  | 3 => 0x54402203
  | 4 => 0x2107
  | 5 => 0xe103
  | 6 => 0x12103
  | 7 => 0x41100
  | 8 => 0x9
  | 9 => 0x8
  | 10 => 0x2
  | 11 => 0x2
  | 12 => 0x2100
  | 13 => 0x21500203
  | 14 => 0x8
  | 15 => 0x54402203
  | _ => 0
def cv_6_b13 : Nat → Nat
  | 0 => 0x53406203
  | 1 => 0x5000e203
  | 2 => 0x40002203
  | 3 => 0x54402203
  | 4 => 0x4802203
  | 5 => 0x2802203
  | 6 => 0x50508203
  | 7 => 0x101103
  | 8 => 0xa
  | 9 => 0xc1103
  | 10 => 0xa
  | 11 => 0x109103
  | 12 => 0x6
  | 13 => 0x3806200
  | 14 => 0x6
  | 15 => 0x53508203
  | _ => 0
def cv_6_b14 : Nat → Nat
  | 0 => 0x40107
  | 1 => 0x2
  | 2 => 0x53480203
  | 3 => 0x2
  | 4 => 0x5
  | 5 => 0x54402203
  | 6 => 0x6103
  | 7 => 0x2109
  | 8 => 0x2
  | 9 => 0x9
  | 10 => 0x6103
  | 11 => 0x544c0203
  | 12 => 0xa
  | 13 => 0x6
  | 14 => 0x40002203
  | 15 => 0x2900203
  | _ => 0
def cv_6_b15 : Nat → Nat
  | 0 => 0x31500203
  | 1 => 0x2802203
  | 2 => 0x9
  | 3 => 0x41103
  | 4 => 0x540c1203
  | 5 => 0x54081203
  | 6 => 0x2103
  | 7 => 0xc5109
  | 8 => 0x2
  | 9 => 0x6100
  | 10 => 0x4
  | 11 => 0x21500204
  | 12 => 0x8
  | 13 => 0x2
  | 14 => 0x3
  | 15 => 0xa100
  | _ => 0
def cv_6_b16 : Nat → Nat
  | 0 => 0x9
  | 1 => 0xc0101
  | 2 => 0x32500203
  | 3 => 0x510c1205
  | 4 => 0x7
  | 5 => 0x2
  | 6 => 0x40103
  | 7 => 0x5840203
  | 8 => 0x101103
  | 9 => 0x3
  | 10 => 0x40040204
  | 11 => 0x40041203
  | 12 => 0x32440203
  | 13 => 0x51402203
  | 14 => 0x6109
  | 15 => 0x58c9203
  | _ => 0
def cv_6_b17 : Nat → Nat
  | 0 => 0x2100
  | 1 => 0x51081203
  | 2 => 0x5
  | 3 => 0x52504203
  | 4 => 0x6
  | 5 => 0x41109
  | 6 => 0x500c5203
  | 7 => 0x81103
  | 8 => 0x2100
  | 9 => 0x85100
  | 10 => 0x9
  | 11 => 0xa
  | 12 => 0x9
  | 13 => 0
  | 14 => 0x32485200
  | 15 => 0x2103
  | _ => 0
def cv_6_b18 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x100103
  | 2 => 0x54402203
  | 3 => 0x3
  | 4 => 0x50504203
  | 5 => 0x2103
  | 6 => 0x100107
  | 7 => 0x2
  | 8 => 0x2103
  | 9 => 0x3
  | 10 => 0x2
  | 11 => 0x10d109
  | 12 => 0x5
  | 13 => 0xa
  | 14 => 0x2
  | 15 => 0x9
  | _ => 0
def cv_6_b19 : Nat → Nat
  | 0 => 0x6
  | 1 => 0x51109203
  | 2 => 0x50105205
  | 3 => 0
  | 4 => 0x3840203
  | 5 => 0x105109
  | 6 => 0x53481203
  | 7 => 0x9
  | 8 => 0
  | 9 => 0x2
  | 10 => 0x504c8203
  | 11 => 0
  | 12 => 0x40103
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x5010d203
  | _ => 0
def cv_6_b20 : Nat → Nat
  | 0 => 0
  | 1 => 0x8
  | 2 => 0x54081203
  | 3 => 0x54002203
  | 4 => 0x54402203
  | 5 => 0x42440203
  | 6 => 0x6
  | 7 => 0x9
  | 8 => 0x40103
  | 9 => 0x54402205
  | 10 => 0x5885203
  | 11 => 0
  | 12 => 0x2109
  | 13 => 0x40109
  | 14 => 0xa100
  | 15 => 0xc5100
  | _ => 0
def cv_6_b21 : Nat → Nat
  | 0 => 0x40103
  | 1 => 0x9
  | 2 => 0x2
  | 3 => 0x6
  | 4 => 0xa
  | 5 => 0x40107
  | 6 => 0x7
  | 7 => 0x6109
  | 8 => 0x2
  | 9 => 0x7
  | 10 => 0x9
  | 11 => 0x3
  | 12 => 0x5
  | 13 => 0x5841203
  | 14 => 0x5
  | 15 => 0xc5100
  | _ => 0
def cv_6_b22 : Nat → Nat
  | 0 => 0x1
  | 1 => 0xc1109
  | 2 => 0x2
  | 3 => 0x12109
  | 4 => 0x52406203
  | 5 => 0x58c9203
  | 6 => 0x2
  | 7 => 0xc5107
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2109
  | 11 => 0x2100
  | 12 => 0x9
  | 13 => 0x1
  | 14 => 0x2
  | 15 => 0x6
  | _ => 0
def cv_6_b23 : Nat → Nat
  | 0 => 0x54440203
  | 1 => 0x85104
  | 2 => 0x50109204
  | 3 => 0x12104
  | 4 => 0x2
  | 5 => 0xc0101
  | 6 => 0x100107
  | 7 => 0x9
  | 8 => 0xc0101
  | 9 => 0x2103
  | 10 => 0x58c9204
  | 11 => 0x6
  | 12 => 0x6
  | 13 => 0
  | 14 => 0
  | 15 => 0xe105
  | _ => 0
def cv_6_b24 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x12104
  | 2 => 0x6109
  | 3 => 0xc4105
  | 4 => 0x2
  | 5 => 0
  | 6 => 0x9
  | 7 => 0x40109
  | 8 => 0x2
  | 9 => 0xa
  | 10 => 0x54402205
  | 11 => 0x50085203
  | 12 => 0
  | 13 => 0xe105
  | 14 => 0x100104
  | 15 => 0
  | _ => 0
def cv_6_b25 : Nat → Nat
  | 0 => 0x54402203
  | 1 => 0x2
  | 2 => 0x3806203
  | 3 => 0x5
  | 4 => 0x5040e203
  | 5 => 0x3
  | 6 => 0x7
  | 7 => 0x100104
  | 8 => 0x5
  | 9 => 0xe100
  | 10 => 0x544c1203
  | 11 => 0x2
  | 12 => 0xa
  | 13 => 0x1
  | 14 => 0x2
  | 15 => 0xa
  | _ => 0
def cv_6_b26 : Nat → Nat
  | 0 => 0x4
  | 1 => 0
  | 2 => 0x100103
  | 3 => 0x6105
  | 4 => 0x40002204
  | 5 => 0x1
  | 6 => 0x500c5209
  | 7 => 0x3
  | 8 => 0x3806204
  | 9 => 0x54041207
  | 10 => 0x12103
  | 11 => 0xe100
  | 12 => 0x3806203
  | 13 => 0xa
  | 14 => 0x2
  | 15 => 0x54402203
  | _ => 0
def cv_6_b27 : Nat → Nat
  | 0 => 0x51402203
  | 1 => 0x12103
  | 2 => 0x2
  | 3 => 0x500c5203
  | 4 => 0xa
  | 5 => 0
  | 6 => 0x5
  | 7 => 0x5
  | 8 => 0x10d105
  | 9 => 0x2
  | 10 => 0x8
  | 11 => 0x8
  | 12 => 0x3
  | 13 => 0x53440203
  | 14 => 0x2103
  | 15 => 0x9
  | _ => 0
def cv_6_b28 : Nat → Nat
  | 0 => 0x10d109
  | 1 => 0x500c9203
  | 2 => 0x7
  | 3 => 0
  | 4 => 0x500c5204
  | 5 => 0x100103
  | 6 => 0x52402203
  | 7 => 0x3
  | 8 => 0x100103
  | 9 => 0x1
  | 10 => 0x9
  | 11 => 0x100103
  | 12 => 0x54402203
  | 13 => 0x510c1203
  | 14 => 0x400c1204
  | 15 => 0xa
  | _ => 0
def cv_6_b29 : Nat → Nat
  | 0 => 0x53041207
  | 1 => 0x2
  | 2 => 0x2
  | 3 => 0xa
  | 4 => 0
  | 5 => 0x100105
  | 6 => 0
  | 7 => 0x6
  | 8 => 0x8
  | 9 => 0xc5100
  | 10 => 0x6
  | 11 => 0x3
  | 12 => 0x9
  | 13 => 0x6105
  | 14 => 0
  | 15 => 0xe100
  | _ => 0
def cv_6_b30 : Nat → Nat
  | 0 => 0x8
  | 1 => 0x54402203
  | 2 => 0x2
  | 3 => 0x41105
  | 4 => 0x5900203
  | 5 => 0x80103
  | 6 => 0x4
  | 7 => 0x6109
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x6
  | 11 => 0x53002203
  | 12 => 0x324c5203
  | 13 => 0x3
  | 14 => 0x2103
  | 15 => 0x50105203
  | _ => 0
def cv_6_b31 : Nat → Nat
  | 0 => 0x500c9203
  | 1 => 0
  | 2 => 0x8
  | 3 => 0x1
  | 4 => 0x40109
  | 5 => 0x510c9203
  | 6 => 0xa
  | 7 => 0x10d105
  | 8 => 0x100105
  | 9 => 0x6
  | 10 => 0
  | 11 => 0x2104
  | 12 => 0x1
  | 13 => 0xa
  | 14 => 0
  | 15 => 0x2104
  | _ => 0
def cv_6_b32 : Nat → Nat
  | 0 => 0x54402203
  | 1 => 0x4840203
  | 2 => 0x40041203
  | 3 => 0x5110d209
  | 4 => 0x41100
  | 5 => 0x4885200
  | 6 => 0x40002204
  | 7 => 0xa
  | 8 => 0x8
  | 9 => 0xa
  | 10 => 0xe100
  | 11 => 0x2107
  | 12 => 0xc1104
  | 13 => 0x54402203
  | 14 => 0x50406203
  | 15 => 0x324c5203
  | _ => 0
def cv_6_b33 : Nat → Nat
  | 0 => 0x50109203
  | 1 => 0x40040203
  | 2 => 0x54041203
  | 3 => 0xc1104
  | 4 => 0x40040204
  | 5 => 0x9
  | 6 => 0x4
  | 7 => 0x1
  | 8 => 0x6
  | 9 => 0x2103
  | 10 => 0x6
  | 11 => 0x2
  | 12 => 0x2103
  | 13 => 0
  | 14 => 0x104107
  | 15 => 0x54402203
  | _ => 0
def cv_6_b34 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x480e203
  | 2 => 0x1
  | 3 => 0x40109
  | 4 => 0x40041203
  | 5 => 0x2100
  | 6 => 0
  | 7 => 0x104103
  | 8 => 0x2
  | 9 => 0x52440204
  | 10 => 0x6107
  | 11 => 0x32500203
  | 12 => 0x52041203
  | 13 => 0x1
  | 14 => 0x2
  | 15 => 0xc9103
  | _ => 0
def cv_6_b35 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x12105
  | 2 => 0x40002203
  | 3 => 0x5840204
  | 4 => 0x100103
  | 5 => 0x4806203
  | 6 => 0xc1103
  | 7 => 0x3900203
  | 8 => 0x2
  | 9 => 0x480e203
  | 10 => 0xc9103
  | 11 => 0xa
  | 12 => 0x380a203
  | 13 => 0x2
  | 14 => 0x101104
  | 15 => 0x51100203
  | _ => 0
def cv_6_b36 : Nat → Nat
  | 0 => 0x9
  | 1 => 0x50105203
  | 2 => 0x400c1203
  | 3 => 0x42441200
  | 4 => 0x2
  | 5 => 0x101104
  | 6 => 0xa
  | 7 => 0x10d109
  | 8 => 0x50085203
  | 9 => 0x2100
  | 10 => 0x100105
  | 11 => 0x100105
  | 12 => 0x2
  | 13 => 0x1900203
  | 14 => 0x4806204
  | 15 => 0x4806203
  | _ => 0
def cv_6_b37 : Nat → Nat
  | 0 => 0x3900203
  | 1 => 0x380a203
  | 2 => 0x400c1203
  | 3 => 0xe103
  | 4 => 0x2104
  | 5 => 0x1
  | 6 => 0xa
  | 7 => 0x3
  | 8 => 0x54406203
  | 9 => 0x50012203
  | 10 => 0x2104
  | 11 => 0x32500203
  | 12 => 0x109103
  | 13 => 0x9
  | 14 => 0x12105
  | 15 => 0x1900204
  | _ => 0
def cv_6_b38 : Nat → Nat
  | 0 => 0x5881203
  | 1 => 0x1900203
  | 2 => 0xc9103
  | 3 => 0x1
  | 4 => 0x9
  | 5 => 0
  | 6 => 0x9
  | 7 => 0x6103
  | 8 => 0x6109
  | 9 => 0x101103
  | 10 => 0x1900204
  | 11 => 0x40041203
  | 12 => 0x101103
  | 13 => 0x40109
  | 14 => 0
  | 15 => 0x2
  | _ => 0
def cv_6_b39 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x2
  | 2 => 0x10002203
  | 3 => 0x50406203
  | 4 => 0x21500203
  | 5 => 0x100105
  | 6 => 0x54402205
  | 7 => 0
  | 8 => 0x544c4203
  | 9 => 0xc9104
  | 10 => 0x2
  | 11 => 0x3
  | 12 => 0x54402203
  | 13 => 0x85100
  | 14 => 0x53402203
  | 15 => 0x84103
  | _ => 0
def cv_6_b40 : Nat → Nat
  | 0 => 0x2103
  | 1 => 0x2
  | 2 => 0x54402203
  | 3 => 0x2103
  | 4 => 0x40085200
  | 5 => 0x50012204
  | 6 => 0x1
  | 7 => 0x53481203
  | 8 => 0x5
  | 9 => 0x53481203
  | 10 => 0x2109
  | 11 => 0x30440203
  | 12 => 0x6103
  | 13 => 0x10d10a
  | 14 => 0x40103
  | 15 => 0x2
  | _ => 0
def cv_6_b41 : Nat → Nat
  | 0 => 0x40103
  | 1 => 0x40041203
  | 2 => 0x6103
  | 3 => 0
  | 4 => 0xc4109
  | 5 => 0xc0105
  | 6 => 0x40002203
  | 7 => 0
  | 8 => 0
  | 9 => 0x2103
  | 10 => 0xa
  | 11 => 0x2
  | 12 => 0xc4105
  | 13 => 0
  | 14 => 0x5240e203
  | 15 => 0xa
  | _ => 0
def cv_6_b42 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x6109
  | 2 => 0x1900203
  | 3 => 0x101109
  | 4 => 0xc1100
  | 5 => 0x9
  | 6 => 0x105104
  | 7 => 0x1
  | 8 => 0
  | 9 => 0x40040203
  | 10 => 0x54440204
  | 11 => 0xa
  | 12 => 0x3
  | 13 => 0x6104
  | 14 => 0x40440203
  | 15 => 0x2
  | _ => 0
def cv_6_b43 : Nat → Nat
  | 0 => 0x3
  | 1 => 0xa
  | 2 => 0xc9102
  | 3 => 0x2
  | 4 => 0x51402203
  | 5 => 0xa
  | 6 => 0x6
  | 7 => 0
  | 8 => 0x8
  | 9 => 0x10002203
  | 10 => 0x2105
  | 11 => 0x100103
  | 12 => 0x105103
  | 13 => 0x6
  | 14 => 0x3
  | 15 => 0x100103
  | _ => 0
def cv_6_b44 : Nat → Nat
  | 0 => 0x54402203
  | 1 => 0x9
  | 2 => 0x54402203
  | 3 => 0x5840203
  | 4 => 0x9
  | 5 => 0x3
  | 6 => 0x2100
  | 7 => 0x6103
  | 8 => 0x3
  | 9 => 0x6104
  | 10 => 0x2
  | 11 => 0x41100
  | 12 => 0x54402203
  | 13 => 0x50105204
  | 14 => 0x2109
  | 15 => 0x6
  | _ => 0
def cv_6_b45 : Nat → Nat
  | 0 => 0x500c9203
  | 1 => 0
  | 2 => 0x85100
  | 3 => 0x2100
  | 4 => 0x12103
  | 5 => 0x1900203
  | 6 => 0x2
  | 7 => 0x50006203
  | 8 => 0x2103
  | 9 => 0x40109
  | 10 => 0x6
  | 11 => 0
  | 12 => 0x40109
  | 13 => 0x2
  | 14 => 0x4
  | 15 => 0x2
  | _ => 0
def cv_6_b46 : Nat → Nat
  | 0 => 0x2109
  | 1 => 0xa
  | 2 => 0x4
  | 3 => 0x100103
  | 4 => 0x1802203
  | 5 => 0x1
  | 6 => 0x53481203
  | 7 => 0x3802200
  | 8 => 0x32500204
  | 9 => 0x2806200
  | 10 => 0x2109
  | 11 => 0x101105
  | 12 => 0x1802204
  | 13 => 0x1802203
  | 14 => 0xa
  | 15 => 0x1
  | _ => 0
def cv_6 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_6_b0 (i % 16)
  | 1 => cv_6_b1 (i % 16)
  | 2 => cv_6_b2 (i % 16)
  | 3 => cv_6_b3 (i % 16)
  | 4 => cv_6_b4 (i % 16)
  | 5 => cv_6_b5 (i % 16)
  | 6 => cv_6_b6 (i % 16)
  | 7 => cv_6_b7 (i % 16)
  | 8 => cv_6_b8 (i % 16)
  | 9 => cv_6_b9 (i % 16)
  | 10 => cv_6_b10 (i % 16)
  | 11 => cv_6_b11 (i % 16)
  | 12 => cv_6_b12 (i % 16)
  | 13 => cv_6_b13 (i % 16)
  | 14 => cv_6_b14 (i % 16)
  | 15 => cv_6_b15 (i % 16)
  | 16 => cv_6_b16 (i % 16)
  | 17 => cv_6_b17 (i % 16)
  | 18 => cv_6_b18 (i % 16)
  | 19 => cv_6_b19 (i % 16)
  | 20 => cv_6_b20 (i % 16)
  | 21 => cv_6_b21 (i % 16)
  | 22 => cv_6_b22 (i % 16)
  | 23 => cv_6_b23 (i % 16)
  | 24 => cv_6_b24 (i % 16)
  | 25 => cv_6_b25 (i % 16)
  | 26 => cv_6_b26 (i % 16)
  | 27 => cv_6_b27 (i % 16)
  | 28 => cv_6_b28 (i % 16)
  | 29 => cv_6_b29 (i % 16)
  | 30 => cv_6_b30 (i % 16)
  | 31 => cv_6_b31 (i % 16)
  | 32 => cv_6_b32 (i % 16)
  | 33 => cv_6_b33 (i % 16)
  | 34 => cv_6_b34 (i % 16)
  | 35 => cv_6_b35 (i % 16)
  | 36 => cv_6_b36 (i % 16)
  | 37 => cv_6_b37 (i % 16)
  | 38 => cv_6_b38 (i % 16)
  | 39 => cv_6_b39 (i % 16)
  | 40 => cv_6_b40 (i % 16)
  | 41 => cv_6_b41 (i % 16)
  | 42 => cv_6_b42 (i % 16)
  | 43 => cv_6_b43 (i % 16)
  | 44 => cv_6_b44 (i % 16)
  | 45 => cv_6_b45 (i % 16)
  | 46 => cv_6_b46 (i % 16)
  | _ => 0

def ch_7_b0 : Nat → Nat
  | 0 => 0x11dc737
  | 1 => 0x1737d88
  | 2 => 0x19bcd0d
  | 3 => 0x1b8a8df
  | 4 => 0x1dd076b
  | 5 => 0x20fff7e
  | 6 => 0x253480f
  | 7 => 0x2c7e1c6
  | 8 => 0x3a5f4b3
  | 9 => 0x3e57276
  | 10 => 0x426a541
  | 11 => 0x499b2c1
  | 12 => 0x5a02dba
  | 13 => 0x5c078cc
  | 14 => 0x6940e55
  | 15 => 0x7540f08
  | _ => 0
def ch_7_b1 : Nat → Nat
  | 0 => 0x75d3abb
  | 1 => 0x7852a5a
  | 2 => 0x8cb2a35
  | 3 => 0x907828d
  | 4 => 0x9703723
  | 5 => 0x9efeca5
  | 6 => 0xa4a1809
  | 7 => 0xa9f6c03
  | 8 => 0xb15b628
  | 9 => 0xb203b97
  | 10 => 0xbbe273a
  | 11 => 0xcc83899
  | 12 => 0xd359d66
  | 13 => 0xd4c5b2b
  | 14 => 0xdb3a33c
  | 15 => 0xdb6ae63
  | _ => 0
def ch_7_b2 : Nat → Nat
  | 0 => 0xde1f81f
  | 1 => 0xe62c7b3
  | 2 => 0xeb2ba8a
  | 3 => 0xecd7e06
  | 4 => 0xedcd707
  | 5 => 0xf1c517e
  | 6 => 0xf970d4b
  | 7 => 0x108a262d
  | 8 => 0x10af5719
  | 9 => 0x10bcd6ce
  | 10 => 0x10dfc44d
  | 11 => 0x10eee49c
  | 12 => 0x1101c9f5
  | 13 => 0x111d5c61
  | 14 => 0x116093e1
  | 15 => 0x117fcfcb
  | _ => 0
def ch_7_b3 : Nat → Nat
  | 0 => 0x118cffeb
  | 1 => 0x11c9fc59
  | 2 => 0x11f546a6
  | 3 => 0x126ac74e
  | 4 => 0x126f593f
  | 5 => 0x12b53745
  | 6 => 0x12d88d17
  | 7 => 0x12fd05a5
  | 8 => 0x131d3b54
  | 9 => 0x133606d9
  | 10 => 0x140ddc32
  | 11 => 0x141f8fdd
  | 12 => 0x1439cce4
  | 13 => 0x14445611
  | 14 => 0x147387c8
  | 15 => 0x147be17a
  | _ => 0
def ch_7_b4 : Nat → Nat
  | 0 => 0x14c25be7
  | 1 => 0x14f312d4
  | 2 => 0x155b0707
  | 3 => 0x161ad833
  | 4 => 0x1658ec56
  | 5 => 0x167ebc1d
  | 6 => 0x16b4e015
  | 7 => 0x16c885cc
  | 8 => 0x1703b38d
  | 9 => 0x17237154
  | 10 => 0x1742223f
  | 11 => 0x17c02815
  | 12 => 0x17c2485d
  | 13 => 0x18035660
  | 14 => 0x180f157b
  | 15 => 0x189246be
  | _ => 0
def ch_7_b5 : Nat → Nat
  | 0 => 0x18b98c20
  | 1 => 0x19179537
  | 2 => 0x196926bf
  | 3 => 0x196939d2
  | 4 => 0x19959b0d
  | 5 => 0x19b15e68
  | 6 => 0x19e4b477
  | 7 => 0x1a2ecfee
  | 8 => 0x1a3039c4
  | 9 => 0x1a442660
  | 10 => 0x1a52295d
  | 11 => 0x1ae55435
  | 12 => 0x1b6588df
  | 13 => 0x1b9b06e3
  | 14 => 0x1bd38e27
  | 15 => 0x1c1160c6
  | _ => 0
def ch_7_b6 : Nat → Nat
  | 0 => 0x1c3bd1d8
  | 1 => 0x1c91f0b5
  | 2 => 0x1d0c6125
  | 3 => 0x1d3ebfa8
  | 4 => 0x1dbf2e79
  | 5 => 0x1eb180c4
  | 6 => 0x1fd5f094
  | 7 => 0x1feab86f
  | 8 => 0x201138cd
  | 9 => 0x2039fdd7
  | 10 => 0x2085ba6f
  | 11 => 0x20bd10b4
  | 12 => 0x212bd532
  | 13 => 0x21d460ea
  | 14 => 0x21f40ce0
  | 15 => 0x22057900
  | _ => 0
def ch_7_b7 : Nat → Nat
  | 0 => 0x220a9a9b
  | 1 => 0x226d9e5f
  | 2 => 0x22b3913a
  | 3 => 0x22ccb644
  | 4 => 0x22f2b390
  | 5 => 0x2358f6eb
  | 6 => 0x23937e85
  | 7 => 0x241a19e7
  | 8 => 0x248349f2
  | 9 => 0x24f1d90e
  | 10 => 0x2547379b
  | 11 => 0x25956519
  | 12 => 0x2698e2d3
  | 13 => 0x26dddbc7
  | 14 => 0x27a4a978
  | 15 => 0x27c93ad1
  | _ => 0
def ch_7_b8 : Nat → Nat
  | 0 => 0x280c0815
  | 1 => 0x2880e0ed
  | 2 => 0x2900b4f7
  | 3 => 0x292c0d97
  | 4 => 0x2974afef
  | 5 => 0x29ac8396
  | 6 => 0x29db6eef
  | 7 => 0x2a339e29
  | 8 => 0x2a5066c5
  | 9 => 0x2a9cb8fe
  | 10 => 0x2aa95048
  | 11 => 0x2c8995d1
  | 12 => 0x2c9d909e
  | 13 => 0x2cd93b1d
  | 14 => 0x2d2b64b7
  | 15 => 0x2d6782ad
  | _ => 0
def ch_7_b9 : Nat → Nat
  | 0 => 0x2d7c3bfb
  | 1 => 0x30187380
  | 2 => 0x3069bd2d
  | 3 => 0x30797d6f
  | 4 => 0x30a94148
  | 5 => 0x30b17a1b
  | 6 => 0x3263f9b8
  | 7 => 0x3265f799
  | 8 => 0x327c9e7a
  | 9 => 0x32db8bcc
  | 10 => 0x33549545
  | 11 => 0x33ac4949
  | 12 => 0x33c0c900
  | 13 => 0x33e83ed8
  | 14 => 0x352b3a59
  | 15 => 0x35a83339
  | _ => 0
def ch_7_b10 : Nat → Nat
  | 0 => 0x35db2393
  | 1 => 0x36209e15
  | 2 => 0x36aa1577
  | 3 => 0x36fa74a8
  | 4 => 0x375c328c
  | 5 => 0x380b1a5e
  | 6 => 0x3860df7e
  | 7 => 0x3889bf72
  | 8 => 0x392a1219
  | 9 => 0x3a4a87f9
  | 10 => 0x3a9cdd1a
  | 11 => 0x3b6b92a3
  | 12 => 0x3b8c25f9
  | 13 => 0x3bbd9fd8
  | 14 => 0x3ca49d89
  | 15 => 0x3d32d040
  | _ => 0
def ch_7_b11 : Nat → Nat
  | 0 => 0x3d9cd9ed
  | 1 => 0x3da14124
  | 2 => 0x3e080024
  | 3 => 0x3f191140
  | 4 => 0x3f643da4
  | 5 => 0x3fd242ec
  | 6 => 0x3fd89f2f
  | 7 => 0x3fe16c1f
  | 8 => 0x3ff1a89f
  | 9 => 0x414c6349
  | 10 => 0x41a234a6
  | 11 => 0x41cd32dd
  | 12 => 0x42de0743
  | 13 => 0x43a4cbbe
  | 14 => 0x43cb0728
  | 15 => 0x440fed92
  | _ => 0
def ch_7_b12 : Nat → Nat
  | 0 => 0x44333198
  | 1 => 0x4488eff6
  | 2 => 0x44aae862
  | 3 => 0x452bb7f6
  | 4 => 0x4541e848
  | 5 => 0x455fb1d0
  | 6 => 0x46d95771
  | 7 => 0x46e757da
  | 8 => 0x4749554c
  | 9 => 0x477294e6
  | 10 => 0x479295b9
  | 11 => 0x47aec13b
  | 12 => 0x482cc711
  | 13 => 0x490e14d7
  | 14 => 0x49dfd619
  | 15 => 0x49e52408
  | _ => 0
def ch_7_b13 : Nat → Nat
  | 0 => 0x4a258bc5
  | 1 => 0x4a93910d
  | 2 => 0x4c50a0f3
  | 3 => 0x4c6505a3
  | 4 => 0x4c8364a3
  | 5 => 0x4c8d80f4
  | 6 => 0x4cae6cf6
  | 7 => 0x4cfebf19
  | 8 => 0x4eb1e752
  | 9 => 0x4ed13bb3
  | 10 => 0x4f01e97c
  | 11 => 0x4f1c75a5
  | 12 => 0x4f4e6d21
  | 13 => 0x4f85907a
  | 14 => 0x50ba5f8b
  | 15 => 0x50c1bb7d
  | _ => 0
def ch_7_b14 : Nat → Nat
  | 0 => 0x5111b384
  | 1 => 0x51529dc4
  | 2 => 0x51a2f1b5
  | 3 => 0x51bfab72
  | 4 => 0x52377d07
  | 5 => 0x526f455b
  | 6 => 0x52c6dafb
  | 7 => 0x53256908
  | 8 => 0x53ebb6ee
  | 9 => 0x53fb90b3
  | 10 => 0x54bb1162
  | 11 => 0x5516b86d
  | 12 => 0x555e780a
  | 13 => 0x55e7a0d6
  | 14 => 0x560409b2
  | 15 => 0x5619d07f
  | _ => 0
def ch_7_b15 : Nat → Nat
  | 0 => 0x57c46348
  | 1 => 0x58bcfd23
  | 2 => 0x59bf3e13
  | 3 => 0x5a910ab5
  | 4 => 0x5b7badac
  | 5 => 0x5b8a9b54
  | 6 => 0x5bcd8fcd
  | 7 => 0x5bf8a09c
  | 8 => 0x5c5597f6
  | 9 => 0x5d45da19
  | 10 => 0x5dfdbd4f
  | 11 => 0x5e4e7aea
  | 12 => 0x5ebd6c47
  | 13 => 0x5faaa432
  | 14 => 0x6014a9d0
  | 15 => 0x60364b42
  | _ => 0
def ch_7_b16 : Nat → Nat
  | 0 => 0x608a602b
  | 1 => 0x6091d258
  | 2 => 0x60a45f32
  | 3 => 0x61318505
  | 4 => 0x615096cd
  | 5 => 0x620d6f8d
  | 6 => 0x621b7fc5
  | 7 => 0x62a89ff7
  | 8 => 0x63e033f7
  | 9 => 0x6438425e
  | 10 => 0x644d1520
  | 11 => 0x64bb1a68
  | 12 => 0x64d6e24c
  | 13 => 0x655e0be1
  | 14 => 0x6608c413
  | 15 => 0x6716b473
  | _ => 0
def ch_7_b17 : Nat → Nat
  | 0 => 0x6724e6de
  | 1 => 0x679b211f
  | 2 => 0x679e3ab8
  | 3 => 0x67fc0bdf
  | 4 => 0x685bd80f
  | 5 => 0x6874221a
  | 6 => 0x68f8c50e
  | 7 => 0x690b0d39
  | 8 => 0x690b8184
  | 9 => 0x69904ec9
  | 10 => 0x6a866f27
  | 11 => 0x6ad54276
  | 12 => 0x6af4746f
  | 13 => 0x6afb3f02
  | 14 => 0x6b3d020a
  | 15 => 0x6bd02c76
  | _ => 0
def ch_7_b18 : Nat → Nat
  | 0 => 0x6bf2d326
  | 1 => 0x6ce0bd3b
  | 2 => 0x6d686cfc
  | 3 => 0x6d6ed5cb
  | 4 => 0x6ee55b73
  | 5 => 0x6f014b91
  | 6 => 0x6f1f7e7a
  | 7 => 0x6f321f15
  | 8 => 0x70821968
  | 9 => 0x70e422b0
  | 10 => 0x7134998b
  | 11 => 0x73e927a1
  | 12 => 0x747725a7
  | 13 => 0x748bed82
  | 14 => 0x752fd481
  | 15 => 0x75a33707
  | _ => 0
def ch_7_b19 : Nat → Nat
  | 0 => 0x7673e45e
  | 1 => 0x76b73a47
  | 2 => 0x76e1ad9c
  | 3 => 0x773a3b4c
  | 4 => 0x7774f1d5
  | 5 => 0x779b444e
  | 6 => 0x78ba6f2e
  | 7 => 0x79200ff0
  | 8 => 0x79fc07f6
  | 9 => 0x79ff8fe9
  | 10 => 0x7a51c304
  | 11 => 0x7a5ac633
  | 12 => 0x7a7938dc
  | 13 => 0x7ac3e108
  | 14 => 0x7b436789
  | 15 => 0x7b7c8fb0
  | _ => 0
def ch_7_b20 : Nat → Nat
  | 0 => 0x7b901b09
  | 1 => 0x7bdc910e
  | 2 => 0x7c1b0504
  | 3 => 0x7d57e2b5
  | 4 => 0x7db0481d
  | 5 => 0x7f82a65d
  | 6 => 0x7fbb0c1d
  | 7 => 0x80067e94
  | 8 => 0x8077f719
  | 9 => 0x816c4ed8
  | 10 => 0x81a2fbbd
  | 11 => 0x82843189
  | 12 => 0x82fc9636
  | 13 => 0x836a9b7e
  | 14 => 0x836cb1a6
  | 15 => 0x83b31a7d
  | _ => 0
def ch_7_b21 : Nat → Nat
  | 0 => 0x84135e95
  | 1 => 0x8507f4ca
  | 2 => 0x8513d73f
  | 3 => 0x85a3bc0f
  | 4 => 0x85cf5b43
  | 5 => 0x861a5c81
  | 6 => 0x86bb2776
  | 7 => 0x87263362
  | 8 => 0x877f470c
  | 9 => 0x87a84624
  | 10 => 0x8899f1fd
  | 11 => 0x88a3b6dc
  | 12 => 0x88c3fb85
  | 13 => 0x8911bc24
  | 14 => 0x8a7a9a9d
  | 15 => 0x8ac1d328
  | _ => 0
def ch_7_b22 : Nat → Nat
  | 0 => 0x8b9a7c8c
  | 1 => 0x8bfac0a4
  | 2 => 0x8c53b688
  | 3 => 0x8ca87718
  | 4 => 0x8d452c7b
  | 5 => 0x8d4f66ca
  | 6 => 0x8d842507
  | 7 => 0x8dbf9f56
  | 8 => 0x8ed4acb6
  | 9 => 0x8f66a91b
  | 10 => 0x90761323
  | 11 => 0x90943691
  | 12 => 0x90970119
  | 13 => 0x91505196
  | 14 => 0x92427637
  | 15 => 0x92a93537
  | _ => 0
def ch_7_b23 : Nat → Nat
  | 0 => 0x92bd4609
  | 1 => 0x93080b4c
  | 2 => 0x9452b81d
  | 3 => 0x9492ddb2
  | 4 => 0x94dbd1b4
  | 5 => 0x95546bd0
  | 6 => 0x956af0e4
  | 7 => 0x958aec45
  | 8 => 0x95a70165
  | 9 => 0x95cb9afe
  | 10 => 0x96608734
  | 11 => 0x96bc0ec5
  | 12 => 0x96f519d9
  | 13 => 0x9790a9e0
  | 14 => 0x98a7fe43
  | 15 => 0x98c8770b
  | _ => 0
def ch_7_b24 : Nat → Nat
  | 0 => 0x98e639c8
  | 1 => 0x991cda3d
  | 2 => 0x99f9d8c3
  | 3 => 0x9a7af97c
  | 4 => 0x9ba44aeb
  | 5 => 0x9bca8518
  | 6 => 0x9bce994c
  | 7 => 0x9bea8a5f
  | 8 => 0x9c0a3ca0
  | 9 => 0x9c26fc24
  | 10 => 0x9cee05e0
  | 11 => 0x9ee8568d
  | 12 => 0xa022680c
  | 13 => 0xa039bc45
  | 14 => 0xa08ce91f
  | 15 => 0xa10a5eb9
  | _ => 0
def ch_7_b25 : Nat → Nat
  | 0 => 0xa203df1f
  | 1 => 0xa304b735
  | 2 => 0xa37ea8d1
  | 3 => 0xa57263d1
  | 4 => 0xa6ea9da8
  | 5 => 0xa7787976
  | 6 => 0xa7e190d1
  | 7 => 0xa8211e54
  | 8 => 0xa86c13e6
  | 9 => 0xa888922b
  | 10 => 0xa8fc3611
  | 11 => 0xa906a98f
  | 12 => 0xaaea7c7e
  | 13 => 0xab4015ea
  | 14 => 0xadb8d1c0
  | 15 => 0xadcd7c31
  | _ => 0
def ch_7_b26 : Nat → Nat
  | 0 => 0xae6ff2a8
  | 1 => 0xaf359018
  | 2 => 0xaff87dae
  | 3 => 0xb0e39820
  | 4 => 0xb141b29a
  | 5 => 0xb1f1f8ae
  | 6 => 0xb25ec8e9
  | 7 => 0xb275c1e6
  | 8 => 0xb297c297
  | 9 => 0xb35ff266
  | 10 => 0xb3c7f7b0
  | 11 => 0xb41a71fa
  | 12 => 0xb6e02c80
  | 13 => 0xb71cf227
  | 14 => 0xb7794bf6
  | 15 => 0xb7f96484
  | _ => 0
def ch_7_b27 : Nat → Nat
  | 0 => 0xb93140c9
  | 1 => 0xb99fd817
  | 2 => 0xb9c192a0
  | 3 => 0xba11faf3
  | 4 => 0xbab4727a
  | 5 => 0xbcc844cb
  | 6 => 0xbd4946fd
  | 7 => 0xbd880469
  | 8 => 0xbd95ab3d
  | 9 => 0xbf3e41cd
  | 10 => 0xbfd6d0e9
  | 11 => 0xc016ba9b
  | 12 => 0xc0edcc81
  | 13 => 0xc165d7e1
  | 14 => 0xc169a7a0
  | 15 => 0xc18ac36b
  | _ => 0
def ch_7_b28 : Nat → Nat
  | 0 => 0xc3827a75
  | 1 => 0xc52d073f
  | 2 => 0xc753aa54
  | 3 => 0xc77d5d96
  | 4 => 0xc7abb727
  | 5 => 0xc8e27018
  | 6 => 0xc9123a57
  | 7 => 0xc972257a
  | 8 => 0xc9d81675
  | 9 => 0xca1e5d15
  | 10 => 0xca965058
  | 11 => 0xcab0ad57
  | 12 => 0xcd52d7cd
  | 13 => 0xcddc3d11
  | 14 => 0xcdef810b
  | 15 => 0xceca0d03
  | _ => 0
def ch_7_b29 : Nat → Nat
  | 0 => 0xcf931936
  | 1 => 0xd0c9d227
  | 2 => 0xd23eabb7
  | 3 => 0xd358ca24
  | 4 => 0xd428db12
  | 5 => 0xd4d37adc
  | 6 => 0xd53a39dc
  | 7 => 0xd6494daf
  | 8 => 0xd696775c
  | 9 => 0xd7cf11d9
  | 10 => 0xd963f390
  | 11 => 0xd992242b
  | 12 => 0xda025fd3
  | 13 => 0xdabcacbb
  | 14 => 0xdb747efc
  | 15 => 0xdbbb29ae
  | _ => 0
def ch_7_b30 : Nat → Nat
  | 0 => 0xdd44ebef
  | 1 => 0xdea4ce9e
  | 2 => 0xdeae0fc1
  | 3 => 0xdf0b1436
  | 4 => 0xe042b81d
  | 5 => 0xe157c57d
  | 6 => 0xe183f5d5
  | 7 => 0xe1f09bdd
  | 8 => 0xe3a3bb46
  | 9 => 0xe45de151
  | 10 => 0xe4ee680b
  | 11 => 0xe64eaf5d
  | 12 => 0xe8dba282
  | 13 => 0xe8f3ed30
  | 14 => 0xeac36ef1
  | 15 => 0xeb5881ba
  | _ => 0
def ch_7_b31 : Nat → Nat
  | 0 => 0xebed4b1a
  | 1 => 0xec58a0db
  | 2 => 0xec663512
  | 3 => 0xec9f0221
  | 4 => 0xece124dd
  | 5 => 0xed36436a
  | 6 => 0xee9a4055
  | 7 => 0xee9b0dd6
  | 8 => 0xefb5a3de
  | 9 => 0xf071128b
  | 10 => 0xf198da04
  | 11 => 0xf2084b3a
  | 12 => 0xf24622c7
  | 13 => 0xf28c5beb
  | 14 => 0xf29f8f19
  | 15 => 0xf2bcd50c
  | _ => 0
def ch_7_b32 : Nat → Nat
  | 0 => 0xf4c886ec
  | 1 => 0xf6b22f67
  | 2 => 0xf78cfa2e
  | 3 => 0xf7af6be0
  | 4 => 0xf8350b36
  | 5 => 0xfb7f4ed8
  | 6 => 0xfe09dc14
  | _ => 0
def ch_7 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_7_b0 (i % 16)
  | 1 => ch_7_b1 (i % 16)
  | 2 => ch_7_b2 (i % 16)
  | 3 => ch_7_b3 (i % 16)
  | 4 => ch_7_b4 (i % 16)
  | 5 => ch_7_b5 (i % 16)
  | 6 => ch_7_b6 (i % 16)
  | 7 => ch_7_b7 (i % 16)
  | 8 => ch_7_b8 (i % 16)
  | 9 => ch_7_b9 (i % 16)
  | 10 => ch_7_b10 (i % 16)
  | 11 => ch_7_b11 (i % 16)
  | 12 => ch_7_b12 (i % 16)
  | 13 => ch_7_b13 (i % 16)
  | 14 => ch_7_b14 (i % 16)
  | 15 => ch_7_b15 (i % 16)
  | 16 => ch_7_b16 (i % 16)
  | 17 => ch_7_b17 (i % 16)
  | 18 => ch_7_b18 (i % 16)
  | 19 => ch_7_b19 (i % 16)
  | 20 => ch_7_b20 (i % 16)
  | 21 => ch_7_b21 (i % 16)
  | 22 => ch_7_b22 (i % 16)
  | 23 => ch_7_b23 (i % 16)
  | 24 => ch_7_b24 (i % 16)
  | 25 => ch_7_b25 (i % 16)
  | 26 => ch_7_b26 (i % 16)
  | 27 => ch_7_b27 (i % 16)
  | 28 => ch_7_b28 (i % 16)
  | 29 => ch_7_b29 (i % 16)
  | 30 => ch_7_b30 (i % 16)
  | 31 => ch_7_b31 (i % 16)
  | 32 => ch_7_b32 (i % 16)
  | _ => 0

def cv_7_b0 : Nat → Nat
  | 0 => 0xc9103
  | 1 => 0x101109
  | 2 => 0x5
  | 3 => 0
  | 4 => 0xa
  | 5 => 0x41105
  | 6 => 0x5
  | 7 => 0x7
  | 8 => 0x100103
  | 9 => 0x10d105
  | 10 => 0x5
  | 11 => 0x6109
  | 12 => 0x7
  | 13 => 0x2109
  | 14 => 0x9
  | 15 => 0xe105
  | _ => 0
def cv_7_b1 : Nat → Nat
  | 0 => 0xa
  | 1 => 0x12105
  | 2 => 0x101109
  | 3 => 0x101103
  | 4 => 0xc1107
  | 5 => 0x105107
  | 6 => 0x101103
  | 7 => 0x109103
  | 8 => 0x105105
  | 9 => 0x5
  | 10 => 0x40103
  | 11 => 0x105107
  | 12 => 0xe103
  | 13 => 0x8
  | 14 => 0xe105
  | 15 => 0x5
  | _ => 0
def cv_7_b2 : Nat → Nat
  | 0 => 0x6103
  | 1 => 0x6105
  | 2 => 0x10d107
  | 3 => 0xc9103
  | 4 => 0x100105
  | 5 => 0x81103
  | 6 => 0x6107
  | 7 => 0x6
  | 8 => 0x85103
  | 9 => 0x6105
  | 10 => 0x41103
  | 11 => 0x101103
  | 12 => 0x109103
  | 13 => 0x85103
  | 14 => 0x41105
  | 15 => 0x5
  | _ => 0
def cv_7_b3 : Nat → Nat
  | 0 => 0
  | 1 => 0x2103
  | 2 => 0x6107
  | 3 => 0xc5103
  | 4 => 0x6107
  | 5 => 0x10d103
  | 6 => 0x9
  | 7 => 0x2
  | 8 => 0x7
  | 9 => 0x10d105
  | 10 => 0x12103
  | 11 => 0x41103
  | 12 => 0x41107
  | 13 => 0x6103
  | 14 => 0x7
  | 15 => 0x12103
  | _ => 0
def cv_7_b4 : Nat → Nat
  | 0 => 0x6105
  | 1 => 0x41107
  | 2 => 0x85103
  | 3 => 0x7
  | 4 => 0x9
  | 5 => 0xe103
  | 6 => 0xc9103
  | 7 => 0x7
  | 8 => 0x81103
  | 9 => 0x2
  | 10 => 0x41103
  | 11 => 0x41105
  | 12 => 0x3
  | 13 => 0x40103
  | 14 => 0x10d103
  | 15 => 0x7
  | _ => 0
def cv_7_b5 : Nat → Nat
  | 0 => 0x12103
  | 1 => 0x10d103
  | 2 => 0x2103
  | 3 => 0xa
  | 4 => 0x10d105
  | 5 => 0x2103
  | 6 => 0x3
  | 7 => 0xc1100
  | 8 => 0x9
  | 9 => 0x2
  | 10 => 0xc5103
  | 11 => 0xe103
  | 12 => 0x100103
  | 13 => 0x2109
  | 14 => 0x100103
  | 15 => 0xa103
  | _ => 0
def cv_7_b6 : Nat → Nat
  | 0 => 0x105109
  | 1 => 0x9
  | 2 => 0xc1103
  | 3 => 0x6
  | 4 => 0x7
  | 5 => 0x109103
  | 6 => 0x2100
  | 7 => 0x40103
  | 8 => 0x100103
  | 9 => 0x5
  | 10 => 0xc9103
  | 11 => 0xa103
  | 12 => 0x5
  | 13 => 0x40109
  | 14 => 0x6103
  | 15 => 0xc5109
  | _ => 0
def cv_7_b7 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x40103
  | 2 => 0x6
  | 3 => 0xe103
  | 4 => 0x2109
  | 5 => 0x7
  | 6 => 0x105109
  | 7 => 0x5
  | 8 => 0xc1109
  | 9 => 0x41103
  | 10 => 0x5
  | 11 => 0x8
  | 12 => 0x109103
  | 13 => 0x6
  | 14 => 0x2103
  | 15 => 0xc9103
  | _ => 0
def cv_7_b8 : Nat → Nat
  | 0 => 0x100103
  | 1 => 0x9
  | 2 => 0x9
  | 3 => 0x40109
  | 4 => 0x6104
  | 5 => 0x2
  | 6 => 0x6103
  | 7 => 0x2103
  | 8 => 0x10d103
  | 9 => 0x2103
  | 10 => 0x2109
  | 11 => 0xa
  | 12 => 0xe103
  | 13 => 0x41103
  | 14 => 0x81103
  | 15 => 0xe109
  | _ => 0
def cv_7_b9 : Nat → Nat
  | 0 => 0xc5109
  | 1 => 0x85103
  | 2 => 0x109103
  | 3 => 0x105103
  | 4 => 0x5
  | 5 => 0x5
  | 6 => 0x2
  | 7 => 0xc1103
  | 8 => 0x5
  | 9 => 0x2105
  | 10 => 0xc1103
  | 11 => 0x6103
  | 12 => 0xc9103
  | 13 => 0x7
  | 14 => 0x5
  | 15 => 0x2107
  | _ => 0
def cv_7_b10 : Nat → Nat
  | 0 => 0x12105
  | 1 => 0x6103
  | 2 => 0x41103
  | 3 => 0xa
  | 4 => 0x7
  | 5 => 0x2
  | 6 => 0x105103
  | 7 => 0x9
  | 8 => 0xc9103
  | 9 => 0x9
  | 10 => 0xa
  | 11 => 0x2
  | 12 => 0x9
  | 13 => 0x100103
  | 14 => 0x41103
  | 15 => 0x100105
  | _ => 0
def cv_7_b11 : Nat → Nat
  | 0 => 0xc1105
  | 1 => 0x6103
  | 2 => 0x6103
  | 3 => 0x9
  | 4 => 0x2103
  | 5 => 0x2103
  | 6 => 0xe103
  | 7 => 0x9
  | 8 => 0x6109
  | 9 => 0x85103
  | 10 => 0x9
  | 11 => 0x5
  | 12 => 0x2
  | 13 => 0x109103
  | 14 => 0x101103
  | 15 => 0x2103
  | _ => 0
def cv_7_b12 : Nat → Nat
  | 0 => 0x9
  | 1 => 0x6103
  | 2 => 0x12103
  | 3 => 0x12105
  | 4 => 0xe103
  | 5 => 0xc5107
  | 6 => 0x12103
  | 7 => 0x6103
  | 8 => 0x6109
  | 9 => 0x40103
  | 10 => 0x9
  | 11 => 0x85103
  | 12 => 0x5
  | 13 => 0x109103
  | 14 => 0x81103
  | 15 => 0x2
  | _ => 0
def cv_7_b13 : Nat → Nat
  | 0 => 0xc1103
  | 1 => 0xc1103
  | 2 => 0x6103
  | 3 => 0x100107
  | 4 => 0x100105
  | 5 => 0x2103
  | 6 => 0xa103
  | 7 => 0x9
  | 8 => 0xa
  | 9 => 0xc1103
  | 10 => 0x101105
  | 11 => 0x2103
  | 12 => 0x41103
  | 13 => 0x2103
  | 14 => 0x2109
  | 15 => 0xe107
  | _ => 0
def cv_7_b14 : Nat → Nat
  | 0 => 0x7
  | 1 => 0xa103
  | 2 => 0x101107
  | 3 => 0x105107
  | 4 => 0x5
  | 5 => 0x9
  | 6 => 0x40103
  | 7 => 0x101103
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x3
  | 11 => 0x5
  | 12 => 0x85103
  | 13 => 0x9
  | 14 => 0x3
  | 15 => 0x2
  | _ => 0
def cv_7_b15 : Nat → Nat
  | 0 => 0x2105
  | 1 => 0x12103
  | 2 => 0x9
  | 3 => 0x2107
  | 4 => 0x101109
  | 5 => 0x101103
  | 6 => 0x9
  | 7 => 0x101103
  | 8 => 0xa
  | 9 => 0x85103
  | 10 => 0x40105
  | 11 => 0x7
  | 12 => 0x7
  | 13 => 0xa
  | 14 => 0x100103
  | 15 => 0x101103
  | _ => 0
def cv_7_b16 : Nat → Nat
  | 0 => 0xa
  | 1 => 0x10d107
  | 2 => 0x12103
  | 3 => 0x2105
  | 4 => 0x85100
  | 5 => 0x81103
  | 6 => 0x5
  | 7 => 0x6103
  | 8 => 0x6
  | 9 => 0x6107
  | 10 => 0x2103
  | 11 => 0x2103
  | 12 => 0x2
  | 13 => 0x6105
  | 14 => 0x5
  | 15 => 0x85103
  | _ => 0
def cv_7_b17 : Nat → Nat
  | 0 => 0x9
  | 1 => 0xa
  | 2 => 0x6103
  | 3 => 0x100103
  | 4 => 0x41105
  | 5 => 0x7
  | 6 => 0x2103
  | 7 => 0xa103
  | 8 => 0x7
  | 9 => 0x3
  | 10 => 0x40103
  | 11 => 0x7
  | 12 => 0x40103
  | 13 => 0xa
  | 14 => 0x105103
  | 15 => 0xc5107
  | _ => 0
def cv_7_b18 : Nat → Nat
  | 0 => 0xc1105
  | 1 => 0x9
  | 2 => 0xa100
  | 3 => 0x2
  | 4 => 0x6105
  | 5 => 0x105103
  | 6 => 0x9
  | 7 => 0x40103
  | 8 => 0x2105
  | 9 => 0x6103
  | 10 => 0xc5100
  | 11 => 0x2
  | 12 => 0x2100
  | 13 => 0x40103
  | 14 => 0x6
  | 15 => 0x2109
  | _ => 0
def cv_7_b19 : Nat → Nat
  | 0 => 0x105105
  | 1 => 0x7
  | 2 => 0x2105
  | 3 => 0x5
  | 4 => 0
  | 5 => 0xc9103
  | 6 => 0x3
  | 7 => 0x3
  | 8 => 0xe105
  | 9 => 0x5
  | 10 => 0x2
  | 11 => 0x3
  | 12 => 0xc5107
  | 13 => 0x2103
  | 14 => 0xc1105
  | 15 => 0x7
  | _ => 0
def cv_7_b20 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x40109
  | 2 => 0x6105
  | 3 => 0x101105
  | 4 => 0x12103
  | 5 => 0xc9103
  | 6 => 0x85103
  | 7 => 0x9
  | 8 => 0xa
  | 9 => 0x10d109
  | 10 => 0xc1105
  | 11 => 0x9
  | 12 => 0x105103
  | 13 => 0x105103
  | 14 => 0x5
  | 15 => 0xe103
  | _ => 0
def cv_7_b21 : Nat → Nat
  | 0 => 0x2103
  | 1 => 0x100103
  | 2 => 0x6
  | 3 => 0x7
  | 4 => 0x7
  | 5 => 0x2105
  | 6 => 0xc5105
  | 7 => 0x3
  | 8 => 0x109103
  | 9 => 0x105103
  | 10 => 0xa
  | 11 => 0x6103
  | 12 => 0x10d109
  | 13 => 0x6103
  | 14 => 0x9
  | 15 => 0x6103
  | _ => 0
def cv_7_b22 : Nat → Nat
  | 0 => 0xe103
  | 1 => 0x2103
  | 2 => 0x40105
  | 3 => 0x101105
  | 4 => 0x6
  | 5 => 0x6103
  | 6 => 0x12109
  | 7 => 0x41103
  | 8 => 0xc1103
  | 9 => 0x109103
  | 10 => 0x6
  | 11 => 0x9
  | 12 => 0xc9103
  | 13 => 0x9
  | 14 => 0x6103
  | 15 => 0x6103
  | _ => 0
def cv_7_b23 : Nat → Nat
  | 0 => 0x5
  | 1 => 0x101105
  | 2 => 0x9
  | 3 => 0x6109
  | 4 => 0x12109
  | 5 => 0x109103
  | 6 => 0x2105
  | 7 => 0xc5103
  | 8 => 0x41103
  | 9 => 0x2103
  | 10 => 0x10d109
  | 11 => 0xc1103
  | 12 => 0x5
  | 13 => 0x41109
  | 14 => 0x9
  | 15 => 0x5
  | _ => 0
def cv_7_b24 : Nat → Nat
  | 0 => 0x85103
  | 1 => 0x5
  | 2 => 0x6109
  | 3 => 0xc5107
  | 4 => 0x40105
  | 5 => 0x2105
  | 6 => 0x2
  | 7 => 0x6109
  | 8 => 0x3
  | 9 => 0x12105
  | 10 => 0x12107
  | 11 => 0x41109
  | 12 => 0x5
  | 13 => 0x101103
  | 14 => 0xc1103
  | 15 => 0x9
  | _ => 0
def cv_7_b25 : Nat → Nat
  | 0 => 0x40105
  | 1 => 0xe107
  | 2 => 0x100105
  | 3 => 0x41103
  | 4 => 0x7
  | 5 => 0x9
  | 6 => 0x41100
  | 7 => 0x101103
  | 8 => 0x9
  | 9 => 0x85103
  | 10 => 0x2103
  | 11 => 0x2103
  | 12 => 0x2
  | 13 => 0xe100
  | 14 => 0x2
  | 15 => 0xa
  | _ => 0
def cv_7_b26 : Nat → Nat
  | 0 => 0x2103
  | 1 => 0x40103
  | 2 => 0x2
  | 3 => 0x2103
  | 4 => 0x2
  | 5 => 0x101103
  | 6 => 0xc9103
  | 7 => 0xa
  | 8 => 0
  | 9 => 0x2
  | 10 => 0xc1103
  | 11 => 0x105105
  | 12 => 0x9
  | 13 => 0x1
  | 14 => 0x105103
  | 15 => 0xc9103
  | _ => 0
def cv_7_b27 : Nat → Nat
  | 0 => 0xc1103
  | 1 => 0x40104
  | 2 => 0x6105
  | 3 => 0x9
  | 4 => 0x2103
  | 5 => 0x5
  | 6 => 0x2
  | 7 => 0x8
  | 8 => 0x5
  | 9 => 0x100104
  | 10 => 0x41109
  | 11 => 0x2
  | 12 => 0x40103
  | 13 => 0
  | 14 => 0x9
  | 15 => 0x12103
  | _ => 0
def cv_7_b28 : Nat → Nat
  | 0 => 0x7
  | 1 => 0x101103
  | 2 => 0x40103
  | 3 => 0x2105
  | 4 => 0x105103
  | 5 => 0x100103
  | 6 => 0xa
  | 7 => 0x12103
  | 8 => 0xa
  | 9 => 0xc9103
  | 10 => 0x101103
  | 11 => 0x40105
  | 12 => 0x6103
  | 13 => 0xa
  | 14 => 0x2103
  | 15 => 0xc9103
  | _ => 0
def cv_7_b29 : Nat → Nat
  | 0 => 0x105103
  | 1 => 0x100103
  | 2 => 0xc1105
  | 3 => 0x2103
  | 4 => 0x40103
  | 5 => 0x1
  | 6 => 0x1
  | 7 => 0x101103
  | 8 => 0
  | 9 => 0x105103
  | 10 => 0x105103
  | 11 => 0x40103
  | 12 => 0x109103
  | 13 => 0x9
  | 14 => 0x10d109
  | 15 => 0x4
  | _ => 0
def cv_7_b30 : Nat → Nat
  | 0 => 0x6103
  | 1 => 0x4
  | 2 => 0x109103
  | 3 => 0x6103
  | 4 => 0x41103
  | 5 => 0
  | 6 => 0x9
  | 7 => 0x6103
  | 8 => 0x101105
  | 9 => 0x3
  | 10 => 0x41103
  | 11 => 0
  | 12 => 0x9
  | 13 => 0x9
  | 14 => 0x12103
  | 15 => 0x9
  | _ => 0
def cv_7_b31 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x3
  | 2 => 0x2105
  | 3 => 0x2
  | 4 => 0x2103
  | 5 => 0x3
  | 6 => 0x5
  | 7 => 0x6109
  | 8 => 0x5
  | 9 => 0x12103
  | 10 => 0x41109
  | 11 => 0x105103
  | 12 => 0x2
  | 13 => 0xc9103
  | 14 => 0x40105
  | 15 => 0
  | _ => 0
def cv_7_b32 : Nat → Nat
  | 0 => 0x2103
  | 1 => 0x2109
  | 2 => 0x40109
  | 3 => 0x6103
  | 4 => 0x2
  | 5 => 0
  | 6 => 0x2109
  | _ => 0
def cv_7 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_7_b0 (i % 16)
  | 1 => cv_7_b1 (i % 16)
  | 2 => cv_7_b2 (i % 16)
  | 3 => cv_7_b3 (i % 16)
  | 4 => cv_7_b4 (i % 16)
  | 5 => cv_7_b5 (i % 16)
  | 6 => cv_7_b6 (i % 16)
  | 7 => cv_7_b7 (i % 16)
  | 8 => cv_7_b8 (i % 16)
  | 9 => cv_7_b9 (i % 16)
  | 10 => cv_7_b10 (i % 16)
  | 11 => cv_7_b11 (i % 16)
  | 12 => cv_7_b12 (i % 16)
  | 13 => cv_7_b13 (i % 16)
  | 14 => cv_7_b14 (i % 16)
  | 15 => cv_7_b15 (i % 16)
  | 16 => cv_7_b16 (i % 16)
  | 17 => cv_7_b17 (i % 16)
  | 18 => cv_7_b18 (i % 16)
  | 19 => cv_7_b19 (i % 16)
  | 20 => cv_7_b20 (i % 16)
  | 21 => cv_7_b21 (i % 16)
  | 22 => cv_7_b22 (i % 16)
  | 23 => cv_7_b23 (i % 16)
  | 24 => cv_7_b24 (i % 16)
  | 25 => cv_7_b25 (i % 16)
  | 26 => cv_7_b26 (i % 16)
  | 27 => cv_7_b27 (i % 16)
  | 28 => cv_7_b28 (i % 16)
  | 29 => cv_7_b29 (i % 16)
  | 30 => cv_7_b30 (i % 16)
  | 31 => cv_7_b31 (i % 16)
  | 32 => cv_7_b32 (i % 16)
  | _ => 0

def ch_8_b0 : Nat → Nat
  | 0 => 0x167ebc1d
  | 1 => 0x17a485a0
  | 2 => 0x19570811
  | 3 => 0x26bd9f66
  | 4 => 0x3d084ce7
  | 5 => 0x44efaef6
  | 6 => 0x46d95771
  | 7 => 0x4e31041e
  | 8 => 0x69904ec9
  | 9 => 0x77cbd182
  | 10 => 0x8302b3d6
  | 11 => 0x8f8b65ae
  | 12 => 0x8ff96af6
  | 13 => 0x9437159c
  | 14 => 0xa0e18795
  | 15 => 0xc0a94172
  | _ => 0
def ch_8_b1 : Nat → Nat
  | 0 => 0xd43a869f
  | 1 => 0xdc21e8ae
  | 2 => 0xe5f2c308
  | 3 => 0xf92dd199
  | 4 => 0xfe971ab2
  | _ => 0
def ch_8 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_8_b0 (i % 16)
  | 1 => ch_8_b1 (i % 16)
  | _ => 0

def cv_8_b0 : Nat → Nat
  | 0 => 0x7
  | 1 => 0x5
  | 2 => 0x7
  | 3 => 0
  | 4 => 0x3
  | 5 => 0x3
  | 6 => 0x9
  | 7 => 0x9
  | 8 => 0x3
  | 9 => 0x3
  | 10 => 0x5
  | 11 => 0x3
  | 12 => 0x3
  | 13 => 0x3
  | 14 => 0x9
  | 15 => 0x5
  | _ => 0
def cv_8_b1 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x3
  | 2 => 0x3
  | 3 => 0x3
  | 4 => 0x3
  | _ => 0
def cv_8 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_8_b0 (i % 16)
  | 1 => cv_8_b1 (i % 16)
  | _ => 0

def chAt : Nat → Nat → Nat
  | 4, i => ch_4 i
  | 5, i => ch_5 i
  | 6, i => ch_6 i
  | 7, i => ch_7 i
  | 8, i => ch_8 i
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | 4, i => cv_4 i
  | 5, i => cv_5 i
  | 6, i => cv_6 i
  | 7, i => cv_7 i
  | 8, i => cv_8 i
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1 roots_x0_1 7 s ws hint
  | 1 => checkCutEntry dom_x1_0 roots_x1_0 5 s ws hint
  | 2 => checkCutEntry dom_x1_1 roots_x1_1 5 s ws hint
  | 3 => checkCutEntry dom_x2_0 roots_x2_0 8 s ws hint
  | 4 => checkCutEntry dom_x2_1 roots_x2_1 8 s ws hint
  | 5 => checkCutEntry dom_x3_0 roots_x3_0 7 s ws hint
  | 6 => checkCutEntry dom_x3_1 roots_x3_1 5 s ws hint
  | 7 => checkCutEntry dom_x4_0 roots_x4_0 7 s ws hint
  | 8 => checkCutEntry dom_x4_1 roots_x4_1 5 s ws hint
  | 9 => checkCutEntry dom_x5_0 roots_x5_0 7 s ws hint
  | 10 => checkCutEntry dom_x5_1 roots_x5_1 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 106 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 106 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 141 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 128 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 141 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 15 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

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

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023200909312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16927600023200909312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023200909312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927600023200909312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78305__k10_aux

theorem PEqualNP.Outside.V_meta_78305__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023200909312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023200909312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78305__k10_aux.upper, PEqualNP.Outside.V_meta_78305__k10_aux.lower⟩
