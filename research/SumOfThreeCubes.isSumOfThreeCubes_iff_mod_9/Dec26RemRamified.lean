import Dec26RemDetect
import Dec26RemExtract
import RamifiedCancellation

/-! Two quadratic polynomials cannot interpolate at all three conjugates
and an integral point when the level has 3-adic valuation exactly one. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

theorem clear_one (q : ℚ) {r : ℤ} (h : (q.den:ℤ)∣r) :
    ∃ a : ℤ, (r:ℚ)*q=a := by
  obtain ⟨l,rfl⟩ := h
  refine ⟨l*q.num,?_⟩
  push_cast
  rw [mul_comm _ (l:ℚ),mul_assoc,Rat.den_mul_eq_num]

theorem impossible {a b c : ℚ} {s m d z : ℤ} (hs : ¬3∣s) (hm : ¬3∣m)
    (hd : 3∣d) (hz : ¬3∣z)
    (he : -3*second (3*(m:ℚ)) a b c s=z)
    (hf : 6*third (3*(m:ℚ)) a b c s=d) : False := by
  let r : ℤ := a.den*b.den*c.den
  have hr : 0<r := by
    have ha := a.den_pos
    have hb := b.den_pos
    have hc := c.den_pos
    unfold r
    positivity
  obtain ⟨A,hA⟩ := clear_one a (r:=r) ⟨b.den*c.den,by unfold r; ring⟩
  obtain ⟨B,hB⟩ := clear_one b (r:=r) ⟨a.den*c.den,by unfold r; ring⟩
  obtain ⟨C,hC⟩ := clear_one c (r:=r) ⟨a.den*b.den,by unfold r; ring⟩
  apply impossible_integral (a:=A) (b:=B) (c:=C) hs hm hd hz hr
  · have h : (z:ℚ)*r^2= -3*second (3*(m:ℚ)) A B C s := by
      rw [←hA,←hB,←hC]
      unfold second at he ⊢
      linear_combination -(r:ℚ)^2*he
    unfold second at h ⊢
    exact_mod_cast h
  · have h : (d:ℚ)*r^3=6*third (3*(m:ℚ)) A B C s := by
      rw [←hA,←hB,←hC]
      unfold third at hf ⊢
      linear_combination -(r:ℚ)^3*hf
    unfold third at h ⊢
    exact_mod_cast h

theorem residues {x y z : ℤ} (h : x^3+y^3+z^3 ≡ 3 [ZMOD 9]) :
    x%3=1 ∧ y%3=1 ∧ z%3=1 := by
  have a := RamifiedCancellation.first_mod_three h
  have b := RamifiedCancellation.first_mod_three (x:=y) (y:=x) (z:=z)
    (by rw [add_comm (y^3)]; exact h)
  have c := RamifiedCancellation.first_mod_three (x:=z) (y:=x) (z:=y)
    (by rw [add_assoc,add_comm]; exact h)
  exact ⟨a,b,c⟩

theorem digits {n x y z : ℤ} (h : 3∣n) (hh : ¬9∣n)
    (e : n=x^3+y^3+z^3) : (¬3∣x+y) ∧ 3∣x-y ∧ ¬3∣z := by
  rcases (by omega : n%9=3 ∨ n%9=6) with h'|h'
  · have u := residues (x:=x) (y:=y) (z:=z) (by rw [←e]; exact h')
    omega
  have u : (-x)^3+(-y)^3+(-z)^3= -n := by rw [e]; ring
  have v := residues (x:=-x) (y:=-y) (z:=-z)
    (by rw [u]; change (-n)%9=3%9; omega)
  omega

theorem no_cuberoot {M : ℤ} (h : 3∣M) (hh : ¬9∣M) (t : ℚ) :
    t^3≠(M:ℚ) := by
  intro e
  obtain ⟨u,hu⟩ := GUCovariant.quarter_cube (q:=t) (a:=4*M) (by push_cast; rw [e])
  rw [hu] at e
  have eq : u^3=M := by exact_mod_cast e
  rw [←eq] at h hh
  obtain ⟨l,rfl⟩ := Int.prime_three.dvd_of_dvd_pow h
  exact hh ⟨3*l^3,by ring⟩

theorem no_two_quadratics {n x y z : ℤ} {D Z : ℚ[X]} (h : 3∣n) (hh : ¬9∣n)
    (e : n=x^3+y^3+z^3) (hD : D.natDegree≤2) (hZ : Z.natDegree≤2)
    (hp : X^3-C (4*(n:ℚ)) ∣ 3*X*D^2+4*Z^3)
    (ed : D.eval ((x+y:ℤ):ℚ)=((x-y:ℤ):ℚ)) (ez : Z.eval ((x+y:ℤ):ℚ)=(z:ℚ)) :
    False := by
  obtain ⟨hs,hd,hz⟩ := digits h hh e
  have hM : 3∣4*n := by omega
  have hM' : ¬9∣4*n := by omega
  have hc := no_cuberoot hM hM'
  push_cast at hc
  have hn : Z≠0 := by
    intro h0
    rw [h0,eval_zero] at ez
    exact hz (by rw [show z=0 by exact_mod_cast ez.symm]; exact dvd_zero _)
  obtain ⟨a,b,c,rfl,rfl⟩ := recover hc hn hZ hD hp
  rw [Deval] at ed
  rw [Zeval] at ez
  obtain ⟨m,hm⟩ := hM
  have hm' : (4:ℚ)*n=3*m := by exact_mod_cast hm
  rw [hm'] at ed ez
  exact impossible hs (show ¬3∣m by omega) hd hz ez ed

#print axioms impossible
#print axioms digits
#print axioms no_two_quadratics

end ThreeCubesResearch.CuspRem
