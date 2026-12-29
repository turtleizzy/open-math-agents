import Dec29StationaryThree

/-! At levels near a binary point the third lift can be an independent cube. -/
namespace ThreeCubesResearch.Stationary

variable {E m b d g U L : ℤ} {j l : ℕ}

theorem binary_lifts (hu : (U:ZMod 3) ≠ 0) (hd : (d:ZMod 3) ≠ 0)
    (hn : (9:ℤ) ∣ m-U) (hg : g ∣ 3) (hb : b = g*d)
    (hL : (3:ℤ)^l = 3*L) (hE : E*(3*g)*L=729)
    (hj : 2 ≤ j) {D : ℤ} (hp : 0 < D) (R T Z : ℤ) :
    let P := (3:ℤ)^j
    ∃ r t v w : ℤ, E*m =
      E*U*(r^3 + 3*b*r*(P^2*t)^2 + (b^3-1)*(P^2*t)^3) +
        (9*P^2*v)^3 + 6561*P^8*w ∧ UnitOne w ∧
      |D*r-R| ≤ D*(9*P^4) ∧ |D*(P^2*t)-T| ≤ D*(9*L*P^4) ∧
      |9*P^2*v-Z| ≤ 81*P^4 := by
  let P := (3:ℤ)^j
  have hP : 0 < P := by unfold P; positivity
  have p3 : (3:ℤ) ∣ P := dvd_pow_self _ (by omega : j ≠ 0)
  obtain ⟨i,hi⟩ := hg
  obtain ⟨f,hf⟩ : 9*g ∣ P^2 := by
    have h : 9*g ∣ (3:ℤ)^3 := ⟨i,by linear_combination 9*hi⟩
    unfold P
    rw [←pow_mul]
    exact dvd_trans h (pow_dvd_pow 3 (by omega))
  have h : (9:ℤ) ∣ (m-3*g*P^4*d*U)-U := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨k-3*g*(g*f)*P^2*d*U,by linear_combination hk-3*g*d*U*P^2*hf⟩
  obtain ⟨r,w,er,hr,hR⟩ := cube hu h hp R (j*4+1)
  rw [pow_succ (3:ℤ) (j*4),pow_mul] at er hR
  change UnitOne r at hr
  have h2 : ((d*U*r:ℤ):ZMod 3) ≠ 0 := by
    push_cast
    rw [hr.eq,mul_one]
    exact mul_ne_zero hd hu
  have he : (3:ℤ) ∣ d*U+3*i*w-L*P^2-d*U*r := by
    obtain ⟨k,hk⟩ := hr
    obtain ⟨s,hs⟩ := p3
    exact ⟨i*w-L*s*P-d*U*k,by linear_combination -d*U*hk-L*P*hs⟩
  obtain ⟨t,a,et,_,hT⟩ := square h2 ((b^3-1)*U*f) he
    (show 0 < D*P^2 by positivity) T (j*2+l)
  rw [pow_add (3:ℤ) (j*2),pow_mul,hL] at et hT
  have hv : (9:ℤ) ∣ (1+9*a-9*P^2)-1 := ⟨a-P^2,by ring⟩
  obtain ⟨v,q,ev,_,hZ⟩ := cube (by simp) hv
    (show 0 < 9*P^2 by positivity) Z (j*2+1)
  rw [pow_succ (3:ℤ) (j*2),pow_mul] at ev hZ
  refine ⟨r,t,v,1+3*q,?_,⟨q,by ring⟩,?_,?_,?_⟩
  · change m-3*g*P^4*d*U = U*r^3+9*(P^4*3)*w at er
    change d*U+3*i*w-L*P^2 = _ + 3*(P^2*(3*L))*a at et
    change 1+9*a-9*P^2 = _ + 9*(P^2*3)*q at ev
    change E*m = E*U*(r^3 + 3*b*r*(P^2*t)^2 + (b^3-1)*(P^2*t)^3) +
        (9*P^2*v)^3 + 6561*P^8*(1+3*q)
    linear_combination E*er + E*3*g*P^4*et + 729*P^6*ev +
      P^6*(1+9*a)*hE + E*9*P^4*w*hi - E*3*U*r*t^2*P^4*hb -
      E*U*(b^3-1)*t^3*P^4*hf
  · exact hR.trans_eq (by ring)
  · rw [←mul_assoc D]
    exact hT.trans_eq (by ring)
  · exact hZ.trans_eq (by ring)

#print axioms binary_lifts

end ThreeCubesResearch.Stationary
