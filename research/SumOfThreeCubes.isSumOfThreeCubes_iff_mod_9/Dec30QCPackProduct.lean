import Dec30QCPack

/-! Multiplication of monomial lists and powers used in the packing certificate. -/
namespace ThreeCubesResearch.QC

namespace Pack

variable {R : Type*} [CommRing R]

def times (a b : Mono) : Mono := ⟨a.p+b.p, a.q+b.q, a.c*b.c⟩

def prod (l k : List Mono) := l.flatMap fun a => k.map (times a)

theorem eval_term (a : Mono) (l : List Mono) (m x : R) :
    eval (l.map (times a)) m x = ((a.c : R)*m^a.p*x^a.q) * eval l m x := by
  induction l with
  | nil => simp [eval]
  | cons b l ih =>
    simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [times, pow_add, Int.cast_mul]
    ring

theorem eval_add (l k : List Mono) (m x : R) :
    eval (l++k) m x = eval l m x + eval k m x := by
  simp [eval]

theorem eval_prod (l k : List Mono) (m x : R) :
    eval (prod l k) m x = eval l m x * eval k m x := by
  induction l with
  | nil => simp [prod, eval]
  | cons a l ih =>
    rw [show prod (a::l) k = k.map (times a) ++ prod l k by rfl, eval_add, eval_term, ih]
    change _ = ((a.c : R)*m^a.p*x^a.q + eval l m x)*eval k m x
    ring

theorem mass_term (a : Mono) (l : List Mono) :
    mass (l.map (times a)) = a.c.natAbs * mass l := by
  induction l with
  | nil => simp [mass]
  | cons b l ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [times, Int.natAbs_mul, Nat.mul_add]

theorem mass_add (l k : List Mono) : mass (l++k) = mass l + mass k := by
  simp [mass]

theorem mass_prod (l k : List Mono) : mass (prod l k) = mass l * mass k := by
  induction l with
  | nil => simp [prod, mass]
  | cons a l ih =>
    rw [show prod (a::l) k = k.map (times a) ++ prod l k by rfl, mass_add, mass_term, ih]
    change _ = (a.c.natAbs+mass l)*mass k
    exact (Nat.add_mul _ _ _).symm

theorem bound_add {l k : List Mono} {d e : ℕ} (hl : bound l d) (hk : bound k e) :
    bound (l++k) (max d e) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact le_max_of_le_left (hl a h)
  · exact le_max_of_le_right (hk a h)

theorem bound_prod {l k : List Mono} {d e : ℕ} (hl : bound l d) (hk : bound k e) :
    bound (prod l k) (d+e) := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hab
  exact Nat.add_le_add (hl b hb) (hk c hc)

def exp (l : List Mono) : ℕ → List Mono
  | 0 => [⟨0,0,1⟩]
  | n+1 => prod (exp l n) l

theorem bound_exp {l : List Mono} {d : ℕ} (hl : bound l d) (n : ℕ) :
    bound (exp l n) (d*n) := by
  induction n with
  | zero => simp [bound, exp]
  | succ n ih =>
    rw [exp, Nat.mul_succ]
    exact bound_prod ih hl

theorem eval_exp (l : List Mono) (n : ℕ) (m x : R) :
    eval (exp l n) m x = eval l m x ^ n := by
  induction n with
  | zero => simp [exp, eval]
  | succ n ih => rw [exp, eval_prod, ih, pow_succ]

theorem mass_exp (l : List Mono) (n : ℕ) :
    mass (exp l n) = mass l ^ n := by
  induction n with
  | zero => simp [exp, mass]
  | succ n ih => rw [exp, mass_prod, ih, pow_succ]

#print axioms eval_exp

end Pack

end ThreeCubesResearch.QC
