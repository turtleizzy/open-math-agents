import Dec30IXRankLift

/-! A second lift. The parameter correction B has degree 26 in s. -/
namespace ThreeCubesResearch.IX.Rank

section
variable {F : Type*} [CommRing F]

private theorem binom3 (b : F) (hb : b^3 = 0) :
    (1+b)^6=1+6*b+15*b^2 ∧ (1+b)^7=1+7*b+21*b^2 ∧
    (1+b)^13=1+13*b+78*b^2 := by
  have h6 : (1+b)^6=1+6*b+15*b^2 := by
    linear_combination (20+15*b+6*b^2+b^3)*hb
  have h7 : (1+b)^7=1+7*b+21*b^2 := by
    linear_combination (1+b)*h6 + 15*hb
  exact ⟨h6,h7,by linear_combination (1+b)^7*h6+(1+6*b+15*b^2)*h7+(231+315*b)*hb⟩

private theorem tay (s b : F) (hb : b^3=0) :
    (1+b)*q (s*(1+b)^6) =
      q s + 91*(1-s)^2*b-546*s*(1-s)*b^2 := by
  obtain ⟨_,h7,h13⟩ := binom3 b hb
  unfold q
  linear_combination 7*s^2*h13 - 26*s*h7


def C (s h : F) := 12*91+h*(7*91*(1-s)^3+12*s*q s)
def num (s h : F) := 72*91^2+(1-s)*q s*h*C s h

private theorem cube_zero (j y h b c : F)
    (hw : IsUnit (72*91^2 : F)) (hh : h^3 = 0)
    (he : 72*91^2*b = j*y*h*c) : b^3=0 := by
  apply (hw.pow 3).mul_left_cancel
  rw [←mul_pow, he, mul_pow, mul_pow, hh, mul_zero, zero_mul, mul_zero]

private theorem square (j y h b m : F)
    (hh : h^3=0)
    (he : 72*91^2*b = j*y*h*(12*91+h*m)) :
    (72*91^2)^2*b^2 = (12*91*j*y*h)^2 := by
  rw [←mul_pow,he]
  linear_combination j^2*y^2*m*(24*91+h*m)*hh

private theorem solve (j y h b s : F)
    (hw : IsUnit (72*91^2 : F)) (hh : h^3=0)
    (he : 72*91^2*b = j*y*h*(12*91+h*(7*91*j^3+12*s*y))) :
    72*(y+91*j^2*b-546*s*j*b^2) = y*(72+12*(j^3*h)+7*(j^3*h)^2) := by
  have hs := square j y h b _ hh he
  apply (hw.pow 2).mul_left_cancel
  linear_combination (72*91^2)*72*91*j^2*he - 72*546*s*j*hs

private theorem reciprocal (u : F) (hu : u^3=0) :
    (1-u)*(72+12*u+7*u^2)^6 = 72^6 := by
  linear_combination (-58692501504-36682813440*u^1-26900729856*u^2-10868981760*u^3-4512568320*u^4-1241158464*u^5-341228160*u^6-61641216*u^7-11236680*u^8-1092455*u^9-117649*u^10)*hu

theorem jet (s h B : F)
    (hw : IsUnit (72*91^2 : F)) (hh : h^3=0)
    (he : 72*91^2*B = num s h)
    (hf : res s = 72^6*h) :
    72^6-s*B^6*q (s*B^6)^6 = 0 := by
  let b := B-1
  have eb : 72*91^2*b = (1-s)*q s*h*C s h := by
    unfold b
    unfold num at he
    linear_combination he
  have hb := cube_zero _ _ _ _ _ hw hh eb
  have es := solve (1-s) (q s) h b s hw hh eb
  rw [←tay s b hb, show 1+b=B by unfold b;ring] at es
  let u := (1-s)^3*h
  have hu : u^3=0 := by rw [show u=(1-s)^3*h from rfl,mul_pow,hh,mul_zero]
  have hn : s*q s^6 = 72^6*(1-u) := by
    have e := factor s
    rw [hf] at e
    unfold u
    linear_combination -e
  have u72 : IsUnit (72:F) := isUnit_of_dvd_unit (dvd_mul_right _ _) hw
  apply (u72.pow 6).mul_left_cancel
  have hpow := congrArg (fun x => x^6) es
  change (72*(B*q (s*B^6)))^6 = (q s*(72+12*u+7*u^2))^6 at hpow
  rw [mul_pow,mul_pow B,mul_pow (q s)] at hpow
  have eq := congrArg (fun x => s*x) hpow
  rw [←mul_assoc s (q s^6),hn] at eq
  rw [mul_assoc (72^6) (1-u),reciprocal u hu] at eq
  linear_combination -eq


private theorem unit_sub {u y : F} (hu : IsUnit u) (hy : y^3=0) :
    IsUnit (u-y) := by
  apply isUnit_of_dvd_unit _ (hu.pow 3)
  exact ⟨u^2+u*y+y^2,by linear_combination hy⟩

private theorem unit_res (s h : F) (hw : IsUnit (72*91^2 : F))
    (hh : h^3=0) (hf : res s=72^6*h) : IsUnit (1-s) := by
  have hu : IsUnit (58692501504 : F) :=
    isUnit_of_dvd_unit ⟨(1283789400389365233:F), by ring⟩ (hw.pow 5)
  have hv : (res s)^3=0 := by rw [hf,mul_pow,hh,mul_zero]
  apply isUnit_of_dvd_unit _ (unit_sub hu hv)
  refine ⟨117649*s^9-2151296*s^8+24211684*s^7-180769232*s^6+1023046990*s^5-4356496928*s^4+14586651892*s^3-36461331728*s^2+69305475529*s^1-80621568000, ?_⟩
  unfold res
  ring

theorem jet_res (s h B : F)
    (hw : IsUnit (72*91^2 : F)) (hh : h^3=0)
    (he : 72*91^2*B = num s h)
    (hf : res s = 72^6*h) :
    res (s*B^6) = 0 := by
  have eb : 72*91^2*(B-1) = (1-s)*q s*h*C s h := by
    unfold num at he
    linear_combination he
  have hb := cube_zero _ _ _ _ _ hw hh eb
  have hdiv : B-1 ∣ s*B^6-s :=
    ⟨s*(B^5+B^4+B^3+B^2+B+1),by ring⟩
  have hnil : (s*B^6-s)^3=0 := by
    obtain ⟨a,ha⟩ := hdiv
    rw [ha,mul_pow,hb,zero_mul]
  have hu : IsUnit (1-s*B^6) := by
    rw [show 1-s*B^6=1-s-(s*B^6-s) by ring]
    exact unit_sub (unit_res s h hw hh hf) hnil
  apply (hu.pow 3).mul_left_cancel
  rw [mul_zero,←factor]
  exact jet s h B hw hh he hf

#print axioms jet_res

#print axioms jet
end

end ThreeCubesResearch.IX.Rank
