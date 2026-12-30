import Dec30CBInterval

/-! Successful nontrivial transfers with simultaneous local cubes and an arbitrary finite exclusion of global classes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Family

theorem success (bad : Finset ℚ) {M : ℤ} (mp : 0<M) (h : ℤ) :
    ∃ n a b c d u v g x y z X Y : ℤ,
      0<n ∧ h<n ∧ 18*M ∣ n+1 ∧ (∀ q : ℤ, n≠q^3) ∧
      Row n a b c d ∧ Primitive a b c ∧ d*c<0 ∧
      Full (3*M*n) a b c d ∧ Free (insert 1 bad) a c ∧
      Hit n a b d u v g ∧ L a b u v=0 ∧
      A a b u v=g*x ∧ B a b u v=g*y ∧ d*H u v=g*z ∧
      x^3+y^3+z^3=n ∧ X^3+Y^3+z^3=n ∧
      x<0 ∧ 0<y ∧ 0<z ∧ h<z ∧ 0<X ∧ 0<Y := by
  obtain ⟨t,th,t2,tm,free⟩ := pick mp (insert 1 bad) (h+1)
  let b := (-t)^3-1
  let r := radius b
  let z := t-1
  have zp : 0<z := by unfold z;omega
  have tp : 0<t := by omega
  have rp : 0<r := radius_pos b
  have bn : b<0 := by
    unfold b
    rw [show (-t)^3-1= -(t^3+1) by ring]
    exact neg_neg_of_pos (by positivity)
  have mi : 18 ∣ t := (dvd_mul_right (18:ℤ) M).trans tm
  have m3 : 3 ∣ t := (show (3:ℤ) ∣ 18 by decide).trans mi
  have m9 : 9*M ∣ -t := dvd_neg.mpr ((show 9*M ∣ 18*M from ⟨2,by ring⟩).trans tm)
  have eq : target t=z^3+b*((-t)*r)^3 := rfl
  obtain ⟨cz,bz⟩ := coprime mi (show b=(-t)^3-1 from rfl) (show r=radius b from rfl)
    (show z=t-1 from rfl)
  obtain ⟨pr,full⟩ := all_local rfl m9 eq cz bz bn.ne rp.ne' zp.ne'
  obtain ⟨p,e⟩ := row rfl rfl eq
  obtain ⟨hit,l,i,j,w⟩ := output rfl (dvd_neg.mpr m3) rfl eq
  obtain ⟨f,xf,yf,nt⟩ := sums t2
  have mm : 18*M ∣ target t+1 := by
    apply tm.trans
    refine ⟨t^2-3*t+3-b*t^2*r^3,?_⟩
    rw [eq]
    unfold z
    ring
  have dp : b*r^2*z*z^3<0 := by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos bn (by positivity)) zp) (by positivity)
  exact ⟨target t,b*r^3,b^2*r^3,z^3,b*r^2*z,1+2*b,-2-b,b*r^3,first b,second b,z,
    t^2*r,t*r,lt_trans tp nt,by omega,mm,noncube t2 m3,p,pr,dp,full,free r z rp.ne',
    hit,l,i,j,w,e,f,xf,yf,zp,by unfold z;omega,by positivity,by positivity⟩

#print axioms success
end Family

end ThreeCubesResearch.Bridge
