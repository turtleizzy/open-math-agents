module
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.CubicCharacter

@[expose] public def eval {p : ℕ} (f : Fin 4 → ℤ) (x y : ZMod p) : ZMod p :=
  (f 0:ZMod p)*x^3+(f 1:ZMod p)*x^2*y+(f 2:ZMod p)*x*y^2+(f 3:ZMod p)*y^3

public def Covers (f : Fin 4 → ℤ) (p : ℕ) : Prop :=
  ∀ t : ZMod p, t≠0 → ∃ x y, eval f x y=t

@[expose] public def fast {p : ℕ} (x : ZMod p) (k : ℕ) : ZMod p :=
  if _h : k=0 then 1 else
    let z := fast (x*x) (k/2)
    if k%2=0 then z else x*z
termination_by k

public theorem fast_eq {p : ℕ} (x : ZMod p) (k : ℕ) : fast x k=x^k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rw [fast]
    split
    · rename_i h; simp [h]
    · rename_i h
      simp only [ih (k/2) (by omega),← pow_two,← pow_mul]
      split
      · rename_i h; congr 1; omega
      · rename_i h; rw [← pow_succ']; congr 1; omega

public abbrev Tests {p : ℕ} (f : Fin 4 → ℤ) (k : ℕ) (u v w : ZMod p × ZMod p) : Prop :=
  let a:=eval f u.1 u.2
  let b:=eval f v.1 v.2
  let c:=eval f w.1 w.2
  a≠0 ∧ b≠0 ∧ c≠0 ∧ fast a k≠fast b k ∧ fast a k≠fast c k ∧ fast b k≠fast c k

private theorem decompose {G : Type*} [CommGroup G] (g : G) (i : ℕ) :
    g^i=g^(i%3)*(g^(i/3))^3 := by
  rw [← pow_mul,← pow_add]; congr 1; omega

private theorem char_equal {G : Type*} [CommGroup G] {g : G} {k i j : ℕ}
    (hg : g^(3*k)=1) (he : i%3=j%3) : (g^i)^k=(g^j)^k := by
  have h (a : ℕ) : ((g^a)^3)^k=1 := by
    rw [← pow_mul,← pow_mul,mul_comm a,pow_mul,hg,one_pow]
  rw [decompose g i,decompose g j,mul_pow,mul_pow,h,h,he]

private theorem correct {G : Type*} [CommGroup G] (g : G) {i j : ℕ} (h : i%3=j%3) :
    ∃ s : G, s^3*g^i=g^j := by
  refine ⟨g^(j/3)/g^(i/3),?_⟩
  rw [decompose g i,decompose g j,h]
  rw [mul_left_comm,div_pow,div_mul_cancel]

public theorem covers_of_tests {p k : ℕ} [Fact p.Prime] {f : Fin 4 → ℤ}
    {u v w : ZMod p × ZMod p} (hk : 3*k=p-1) (h : Tests f k u v w) : Covers f p := by
  intro t ht
  obtain ⟨h0,h1,h2,h01,h02,h12⟩ := h
  simp only [fast_eq] at h01 h02 h12
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  obtain ⟨i,hi⟩ := hg (Units.mk0 _ h0)
  obtain ⟨j,hj⟩ := hg (Units.mk0 _ h1)
  obtain ⟨l,hl⟩ := hg (Units.mk0 _ h2)
  obtain ⟨m,hm⟩ := hg (Units.mk0 t ht)
  have gk : g^(3*k)=1 := hk ▸ ZMod.units_pow_card_sub_one_eq_one p g
  have sep {a b : ℕ} {s z : ZMod p} (ha : ((g^a:(ZMod p)ˣ):ZMod p)=s)
      (hb : ((g^b:(ZMod p)ˣ):ZMod p)=z) (hn : s^k≠z^k) : a%3≠b%3 := by
    intro e; apply hn
    simpa only [Units.val_pow_eq_pow_val,← ha,← hb] using congrArg Units.val (char_equal gk e)
  have ei := congrArg Units.val hi
  have ej := congrArg Units.val hj
  have el := congrArg Units.val hl
  have sij := sep ei ej h01
  have sil := sep ei el h02
  have sjl := sep ej el h12
  have fix {r : ℕ} {s : ZMod p × ZMod p} (es : ((g^r:(ZMod p)ˣ):ZMod p)=eval f s.1 s.2)
      (e : r%3=m%3) : ∃ x y, eval f x y=t := by
    obtain ⟨c,hc⟩ := correct g e
    refine ⟨(c:ZMod p)*s.1,(c:ZMod p)*s.2,?_⟩
    have he : (c:ZMod p)^3*eval f s.1 s.2=t := by
      simpa only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0,← es] using
        congrArg Units.val (hc.trans hm)
    rw [← he]; unfold eval; ring
  have any : i%3=m%3 ∨ j%3=m%3 ∨ l%3=m%3 := by omega
  rcases any with e|e|e
  · exact fix ei e
  · exact fix ej e
  · exact fix el e

end ThreeCubesResearch.CubicCharacter
