import Dec29MixedDiffMargin
import Dec29FiniteDiffSize
import Dec28XSTriRegular
import Dec28XSTriAbsolute

/-! From a short list of shifts to a coherent row with a prescribed fixed surplus. -/
namespace ThreeCubesResearch.MixedDiff

open XS.Tri XS.Tri.Six Stationary FiniteDiff

variable {j : ℕ} {m H : ℤ} {L : List ℕ}

theorem regular (hm : UnitOne m) (hj : 2 ≤ j) (hl : 0 ∉ L)
    (mass : Mass L H) (span : depth L + 1 ≤ j*2)
    (small : H * (108 * 3^j * ((L.sum:ℤ)+1)) ≤ 3^depth L) :
    Regular (3*m) (j*3+(depth L+1)) (j*3) := by
  let P := (3:ℤ)^j
  let Q := (3:ℤ)^(depth L+1)
  have hP : 0 < P := by unfold P; positivity
  have p3 : (3:ℤ) ∣ P := dvd_pow_self _ (by omega : j ≠ 0)
  have hQ : Q ∣ P^2 := by
    unfold P Q
    rw [←pow_mul]
    exact pow_dvd_pow _ span
  obtain ⟨c,U,g,r,v,B,e,hg,cb,hc,hu,h,hr,hv,hb,br,bv⟩ := choose_base hm hj
  have hx : ¬(3:ℤ) ∣ -4*c*U*r*v := by
    apply mt (ZMod.intCast_zmod_eq_zero_iff_dvd (-4*c*U*r*v) 3).mpr
    push_cast
    rw [hc.eq,hu.eq,hr.eq,hv.eq]
    decide
  have hh : H * cost P 1 L.sum ≤ 3^depth L := by simpa only [cost,mul_one] using small
  have hr' : (3:ℤ) ∣ r-1 := hr
  obtain ⟨i,hi,t,ht,hw,hs⟩ := margin hl mass
    (show 0 < cost P 1 L.sum by unfold cost; positivity) hh
    (show ¬(3:ℤ) ∣ 2*r by omega) hx (B:=B) (by omega)
  have hd := fits hP (by decide : (0:ℤ)<1) cb br bv hi hs
  have de : Q ∣ B-12*c*U*r*v*(1*i)-2*r*t^2 := by
    convert! hw using 1
    ring
  have hu' : (3:ℤ) ∣ mid c r v P (1*i)-1 := exchange_unit hr p3 _ _ _
  have ha := exchange e hg h hQ de
  let a := mid c r v P (1*i)
  let z := FiniteDiff.last c r v P (1*i)
  have hs' : (3:ℤ)^(j*3+(depth L+1)) = P^3*Q := by unfold P Q;rw [pow_add,pow_mul]
  have he : (3:ℤ)^(j*3+(depth L+1)+j*3+1) = 3*P^6*Q := by
    rw [pow_succ',pow_add,hs',pow_mul]
    change 3*(P^3*Q*P^3)=_
    ring
  unfold Regular
  refine ⟨a+P^3*t,a-P^3*t,z,2*t,j*3,?_,?_,?_,?_,by omega,le_rfl,by omega,?_,?_⟩
  · rw [hs']; exact hd.1
  · rw [hs']; exact hd.2.1
  · rw [hs']; exact hd.2.2
  · change (3:ℤ) ∣ a-1 at hu'
    omega
  · rw [pow_mul];unfold P;ring
  · rw [he];exact ha

theorem row {n : ℤ} (hn : n%9=3 ∨ n%9=6) (hj : 2 ≤ j) (hl : 0 ∉ L)
    (mass : Mass L H) (span : depth L+1 ≤ j*2)
    (small : H*(108*3^j*((L.sum:ℤ)+1)) ≤ 3^depth L) :
    Strong n (j*3+(depth L+1)) (j*3+1) := by
  rcases hn with hn|hn
  · obtain ⟨m,e,hm⟩ : ∃ m : ℤ, n=3*m ∧ (3:ℤ) ∣ m-1 := ⟨n/3,by omega,by omega⟩
    rw [e]
    exact (regular hm hj hl mass span small).paired.solve
  obtain ⟨m,e,hm⟩ : ∃ m : ℤ, n=-(3*m) ∧ (3:ℤ) ∣ m-1 := ⟨(-n)/3,by omega,by omega⟩
  rw [e]
  exact (regular hm hj hl mass span small).paired.solve.neg

#print axioms regular
#print axioms row

end ThreeCubesResearch.MixedDiff
