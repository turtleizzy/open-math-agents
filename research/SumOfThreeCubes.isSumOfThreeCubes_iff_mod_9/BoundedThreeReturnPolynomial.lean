module

public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! A kernel-evaluated coefficient certificate for bounded cubic-trace return charts.
Lists are in ascending order of degree. Different lists of trailing zeros compare equal. -/
namespace ThreeCubesResearch.BoundedThreeReturnPolynomial

@[expose] public def eval (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::as => a+t*eval t as

@[expose] public def plus (p q : List ℤ) : List ℤ :=
  match p, q with
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b)::plus as bs

@[expose] public def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, bs => plus (bs.map (a*·)) (0::times as bs)

@[expose] public def cubic (f : List ℤ) := times f (times f f)

private theorem eval_plus (t : ℤ) (p q : List ℤ) :
    eval t (plus p q)=eval t p+eval t q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a as ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b bs => simp only [plus,eval,ih]; ring

private theorem eval_scale (t a : ℤ) (p : List ℤ) :
    eval t (p.map (a*·))=a*eval t p := by
  induction p with
  | nil => simp [eval]
  | cons x xs ih => simp only [List.map_cons,eval,ih]; ring

private theorem eval_times (t : ℤ) (p q : List ℤ) :
    eval t (times p q)=eval t p*eval t q := by
  induction p with
  | nil => simp [times,eval]
  | cons x xs ih => simp only [times,eval_plus,eval_scale,eval,ih]; ring

private theorem eval_cubic (t : ℤ) (p : List ℤ) : eval t (cubic p)=(eval t p)^3 := by
  simp only [cubic,eval_times]
  ring

@[expose] public def mass : List ℤ → ℕ
  | [] => 0
  | c::cs => c.natAbs+mass cs

@[expose] public def Chart (r m : ℤ) (d a b c : List ℤ) : Prop :=
  let dif := plus (plus (cubic a) (plus (cubic b) (cubic c)))
    ((times [3*r,3*m] (cubic d)).map (-1*·))
  dif.all (·==0) ∧ (d.headD 0)%3≠0 ∧ d.tail.all (fun v => v%3==0) ∧
    d.length≤24 ∧ a.length≤25 ∧ b.length≤25 ∧ c.length≤25 ∧
    mass d≤10^352 ∧ mass a≤10^352 ∧ mass b≤10^352 ∧ mass c≤10^352

private theorem eval_zero (t : ℤ) {p : List ℤ} (h : p.all (·==0)) : eval t p=0 := by
  induction p with
  | nil => rfl
  | cons a as ih => simp at h; simp [eval,h.1,ih (by simpa using h.2)]

private theorem eval_three (t : ℤ) {p : List ℤ}
    (h : p.all (fun v => v%3==0)) : 3∣eval t p := by
  induction p with
  | nil => simp [eval]
  | cons a as ih =>
    simp at h
    exact dvd_add h.1 (dvd_mul_of_dvd_right (ih (by simpa using h.2)) t)

public theorem bound (n : ℕ) (t : ℤ) (p : List ℤ) (hp : p.length≤n+1) :
    (eval t p).natAbs ≤ mass p*(1+t.natAbs)^n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [eval,mass]
    | cons a as =>
      have hl : as.length=0 := by simpa using hp
      have he := List.length_eq_zero_iff.mp hl
      subst as
      simp [eval,mass]
  | succ n ih =>
    cases p with
    | nil => simp [eval,mass]
    | cons a as =>
      have hp' : as.length≤n+1 := by simpa using hp
      have hh := ih as hp'
      have power : 0<(1+t.natAbs)^(n+1) := by positivity
      calc
        _ ≤ a.natAbs+t.natAbs*(eval t as).natAbs := by
          simpa only [eval,Int.natAbs_mul] using Int.natAbs_add_le a (t*eval t as)
        _ ≤ a.natAbs + t.natAbs*(mass as*(1+t.natAbs)^n) := by gcongr
        _ ≤ (a.natAbs+mass as)*(1+t.natAbs)^(n+1) := by
          have ha := Nat.le_mul_of_pos_right a.natAbs power
          rw [pow_succ] at ha ⊢
          nlinarith only [ha,Nat.zero_le (mass as*(1+t.natAbs)^n)]
        _ = _ := rfl

public theorem use_chart {r m : ℤ} {d a b c : List ℤ} (h : Chart r m d a b c) (t : ℤ) :
    ¬(3:ℤ)∣eval t d ∧ (eval t a)^3+(eval t b)^3+(eval t c)^3=(eval t d)^3*(3*(r+m*t)) ∧
    (eval t d).natAbs≤10^352*(1+t.natAbs)^23 ∧
    (eval t a).natAbs≤10^352*(1+t.natAbs)^24 ∧
    (eval t b).natAbs≤10^352*(1+t.natAbs)^24 ∧
    (eval t c).natAbs≤10^352*(1+t.natAbs)^24 := by
  obtain ⟨eqn,h₀,h₁,hd,ha,hb,hc,md,ma,mb,mc⟩ := h
  have e := eval_zero t eqn
  simp only [eval_plus,eval_cubic,eval_scale,eval_times,eval] at e
  refine ⟨?_,by linear_combination e, (bound 23 t d hd).trans (by gcongr),
    (bound 24 t a ha).trans (by gcongr),(bound 24 t b hb).trans (by gcongr),
    (bound 24 t c hc).trans (by gcongr)⟩
  cases d with
  | nil => simp at h₀
  | cons v vs =>
    change v%3≠0 at h₀
    change ¬(3:ℤ)∣v+t*eval t vs
    intro bad
    exact h₀ (Int.emod_eq_zero_of_dvd ((dvd_add_left
      (dvd_mul_of_dvd_right (eval_three t h₁) t)).mp bad))

@[expose] public def At (k : ℤ) (H : ℕ) : Prop :=
  ∃ D a b c : ℤ, ¬(3:ℤ)∣D ∧ a^3+b^3+c^3=D^3*(3*k) ∧
    D.natAbs≤10^352*H^23 ∧ a.natAbs≤10^352*H^24 ∧ b.natAbs≤10^352*H^24 ∧ c.natAbs≤10^352*H^24

public theorem choose_chart {r m : ℤ} {d a b c : List ℤ}
    (h : Chart r m d a b c) (t : ℤ) : At (r+m*t) (1+t.natAbs) :=
  ⟨_,_,_,_,use_chart h t⟩

#print axioms use_chart
end ThreeCubesResearch.BoundedThreeReturnPolynomial
