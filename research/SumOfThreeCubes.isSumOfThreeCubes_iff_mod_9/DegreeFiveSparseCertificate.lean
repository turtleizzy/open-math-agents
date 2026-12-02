import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic

/-! # Verifying integer polynomial combinations in four variables

Each exponent tuple uses four base-64 digits. When both factors have digits
below 32, addition of keys gives the exponents of the product. Merging equal
keys preserves evaluation for lists in any order.
-/
namespace ThreeCubesResearch.DegreeFiveSparseCertificate

abbrev Sparse := List (ℕ × ℤ)
abbrev Product := ℤ × Sparse × Sparse

def monomial (a v w z : ℚ) (k : ℕ) : ℚ :=
  a ^ (k % 64) * v ^ (k / 64 % 64) * w ^ (k / 4096 % 64) * z ^ (k / 262144)

def admissible (k : ℕ) : Bool :=
  k % 64 < 32 && k / 64 % 64 < 32 && k / 4096 % 64 < 32

theorem monomial_add (a v w z : ℚ) {k l : ℕ} (hk : admissible k) (hl : admissible l) :
    monomial a v w z (k+l) = monomial a v w z k * monomial a v w z l := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at hk hl
  have step (i j : ℕ) (hi : i%64 < 32) (hj : j%64 < 32) :
      (i+j)/64=i/64+j/64 ∧ (i+j)%64=i%64+j%64 := by constructor <;> omega
  obtain ⟨d0,h0⟩ := step k l hk.1.1 hl.1.1
  obtain ⟨d1,m1⟩ := step (k/64) (l/64) hk.1.2 hl.1.2
  obtain ⟨d2,m2⟩ := step (k/4096) (l/4096) hk.2 hl.2
  have h1 := (congrArg (fun i : ℕ => i%64) d0).trans m1
  have mid : (k+l)/4096 = k/4096+l/4096 := by
    simpa only [Nat.div_div_eq_div_mul, show 64*64=4096 from rfl] using
      ((congrArg (fun i : ℕ => i/64) d0).trans d1)
  have h2 := (congrArg (fun i : ℕ => i%64) mid).trans m2
  have h3 : (k+l)/262144 = k/262144+l/262144 := by
    simpa only [Nat.div_div_eq_div_mul, show 4096*64=262144 from rfl] using
      ((congrArg (fun i : ℕ => i/64) mid).trans d2)
  simp only [monomial,h0,h1,h2,h3,pow_add]
  ring

def eval (a v w z : ℚ) : Sparse → ℚ
  | [] => 0
  | (k,c)::p => (c : ℚ)*monomial a v w z k + eval a v w z p

private theorem eval_append (a v w z : ℚ) (p q : Sparse) :
    eval a v w z (p++q) = eval a v w z p + eval a v w z q := by
  induction p with
  | nil => simp [eval]
  | cons t p ih => obtain ⟨k,c⟩ := t; simp [eval,ih,add_assoc]

def mergeFuel : ℕ → Sparse → Sparse → Sparse
  | 0, p, q => p++q
  | _+1, [], q => q
  | _+1, p, [] => p
  | fuel+1, (k,c)::p, (l,d)::q =>
      if k = l then
        let e := c+d
        if e=0 then mergeFuel fuel p q else (k,e)::mergeFuel fuel p q
      else if k < l then (k,c)::mergeFuel fuel p ((l,d)::q)
      else (l,d)::mergeFuel fuel ((k,c)::p) q

def merge (p q : Sparse) : Sparse := mergeFuel (p.length+q.length) p q

private theorem eval_merge (a v w z : ℚ) (p q : Sparse) :
    eval a v w z (merge p q) = eval a v w z p + eval a v w z q := by
  suffices ∀ fuel (p q : Sparse), eval a v w z (mergeFuel fuel p q) =
    eval a v w z p + eval a v w z q from this _ p q
  intro fuel
  induction fuel with
  | zero => exact eval_append a v w z
  | succ fuel ih =>
    intro p q
    cases p with
    | nil => cases q <;> simp [mergeFuel,eval]
    | cons s p =>
      cases q with
      | nil => simp [mergeFuel,eval]
      | cons t q =>
        obtain ⟨k,c⟩ := s
        obtain ⟨l,d⟩ := t
        by_cases e : k=l
        · subst l
          by_cases h : c+d=0
          · have eq : (c : ℚ)+d=0 := by exact_mod_cast h
            simp [mergeFuel,h,ih,eval]; linear_combination -(monomial a v w z k)*eq
          · simp [mergeFuel,h,ih,eval]; ring
        · by_cases lt : k<l <;> simp [mergeFuel,e,lt,ih,eval] <;> ring

def row (s : ℕ × ℤ) (q : Sparse) : Sparse :=
  q.map fun t => (s.1+t.1,s.2*t.2)

private theorem eval_row (a v w z : ℚ) (s : ℕ × ℤ) (q : Sparse)
    (hs : admissible s.1) (hq : q.all fun t => admissible t.1) :
    eval a v w z (row s q) = (s.2:ℚ)*monomial a v w z s.1 * eval a v w z q := by
  induction q with
  | nil => simp [row,eval]
  | cons t q ih =>
    obtain ⟨l,d⟩ := t
    simp only [List.all_cons,Bool.and_eq_true] at hq
    change (↑(s.2*d):ℚ)*monomial a v w z (s.1+l) + eval a v w z (row s q) = _
    rw [monomial_add a v w z hs hq.1,ih hq.2]
    simp [eval]; ring

def multiply : Sparse → Sparse → Sparse
  | [], _ => []
  | s::p,q => merge (row s q) (multiply p q)

theorem eval_multiply (a v w z : ℚ) (p q : Sparse)
    (hp : p.all fun t => admissible t.1) (hq : q.all fun t => admissible t.1) :
    eval a v w z (multiply p q) = eval a v w z p * eval a v w z q := by
  induction p with
  | nil => simp [multiply,eval]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    simp only [List.all_cons,Bool.and_eq_true] at hp
    rw [multiply,eval_merge,eval_row _ _ _ _ _ _ hp.1 hq,ih hp.2]
    simp only [eval]; ring

def scale (s : ℤ) (p : Sparse) : Sparse := p.map fun t => (t.1,s*t.2)

private theorem eval_scale (a v w z : ℚ) (s : ℤ) (p : Sparse) :
    eval a v w z (scale s p) = (s:ℚ)*eval a v w z p := by
  induction p with
  | nil => simp [eval,scale]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    change (↑(s*c):ℚ)*monomial a v w z k + eval a v w z (scale s p) = _
    rw [ih]; simp [eval]; ring

def combine : List Product → Sparse
  | [] => []
  | (s,p,q)::r => merge (scale s (multiply p q)) (combine r)

def value (a v w z : ℚ) : List Product → ℚ
  | [] => 0
  | (s,p,q)::r => (s:ℚ)*eval a v w z p*eval a v w z q+value a v w z r

def checked (r : List Product) : Bool :=
  (r.all fun t => (t.2.1.all fun x => admissible x.1) &&
    (t.2.2.all fun x => admissible x.1)) && (combine r).isEmpty

theorem zero_of_checked (a v w z : ℚ) (r : List Product) (ok : checked r) :
    value a v w z r = 0 := by
  simp only [checked,Bool.and_eq_true,List.isEmpty_iff] at ok
  have sound (s : List Product) (hs : s.all fun t => (t.2.1.all fun x => admissible x.1) &&
      (t.2.2.all fun x => admissible x.1)) :
      eval a v w z (combine s) = value a v w z s := by
    induction s with
    | nil => rfl
    | cons t s ih =>
      obtain ⟨c,p,q⟩ := t
      simp only [List.all_cons,Bool.and_eq_true] at hs
      rw [combine,eval_merge,eval_scale,eval_multiply _ _ _ _ _ _ hs.1.1 hs.1.2,ih hs.2]
      simp only [value]; ring
  rw [← sound r ok.1,ok.2]; rfl

#print axioms zero_of_checked

/-- Keep one congruence class of exponents throughout multiplication. This
permits independent small kernel computations even for long products. -/
def slicedRow (m j : ℕ) (s : ℕ × ℤ) : Sparse → Sparse
  | [] => []
  | (l,d)::q =>
    if (s.1+l)%m=j then (s.1+l,s.2*d)::slicedRow m j s q else slicedRow m j s q

def slicedMultiply (m j : ℕ) : Sparse → Sparse → Sparse
  | [], _ => []
  | s::p,q => merge (slicedRow m j s q) (slicedMultiply m j p q)

def slicedSum (m j : ℕ) : List Product → Sparse
  | [] => []
  | (s,p,q)::r => merge (scale s (slicedMultiply m j p q)) (slicedSum m j r)

private theorem single_sum {m : ℕ} (hm : 0<m) (k : ℕ) (y : ℚ) :
    (∑ j : Fin m, if k%m=j.val then y else 0)=y := by
  let i : Fin m := ⟨k%m,Nat.mod_lt _ hm⟩
  have eq (j : Fin m) : k%m=j.val ↔ j=i := ⟨fun h => Fin.ext h.symm,fun h => h ▸ rfl⟩
  simp_rw [eq]
  simp

private theorem sum_rows {m : ℕ} (hm : 0<m) (a v w z : ℚ) (s : ℕ × ℤ) (q : Sparse) :
    (∑ j : Fin m, eval a v w z (slicedRow m j.val s q)) = eval a v w z (row s q) := by
  induction q with
  | nil => simp [slicedRow,row,eval]
  | cons t q ih =>
    obtain ⟨l,d⟩ := t
    have split (j : Fin m) : eval a v w z (slicedRow m j s ((l,d)::q)) =
        (if (s.1+l)%m=j.val then (↑(s.2*d):ℚ)*monomial a v w z (s.1+l) else 0) +
          eval a v w z (slicedRow m j s q) := by
      by_cases eq : (s.1+l)%m=j.val <;> simp [slicedRow,eq,eval]
    simp_rw [split]
    rw [Finset.sum_add_distrib,single_sum hm,ih]
    rfl

private theorem sum_mult {m : ℕ} (hm : 0<m) (a v w z : ℚ) (p q : Sparse) :
    (∑ j : Fin m, eval a v w z (slicedMultiply m j.val p q)) = eval a v w z (multiply p q) := by
  induction p with
  | nil => simp [slicedMultiply,multiply,eval]
  | cons s p ih =>
    simp only [slicedMultiply,multiply,eval_merge,Finset.sum_add_distrib,sum_rows hm,ih]

theorem zero_of_slices {m : ℕ} (hm : 0<m) (a v w z : ℚ) (r : List Product)
    (safe : r.all fun t => (t.2.1.all fun x => admissible x.1) && (t.2.2.all fun x => admissible x.1))
    (ok : ∀ j : Fin m, (slicedSum m j.val r).isEmpty) : value a v w z r = 0 := by
  have accum (s : List Product) (hs : s.all fun t => (t.2.1.all fun x => admissible x.1) &&
      (t.2.2.all fun x => admissible x.1)) :
      (∑ j : Fin m, eval a v w z (slicedSum m j.val s)) = value a v w z s := by
    induction s with
    | nil => simp [slicedSum,eval,value]
    | cons t s ih =>
      obtain ⟨c,p,q⟩ := t
      simp only [List.all_cons,Bool.and_eq_true] at hs
      simp only [slicedSum,eval_merge,eval_scale,Finset.sum_add_distrib,← Finset.mul_sum,
        sum_mult hm,eval_multiply _ _ _ _ _ _ hs.1.1 hs.1.2,ih hs.2,value,mul_assoc]
  rw [← accum r safe]
  exact Finset.sum_eq_zero fun j _ => by rw [List.isEmpty_iff.mp (ok j)]; rfl

#print axioms zero_of_slices
end ThreeCubesResearch.DegreeFiveSparseCertificate
