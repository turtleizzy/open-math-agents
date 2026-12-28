import Dec28XSTriMotion
import Dec28XSTriProtected

/-! Exact characterization of a coherent fixed-surplus row at the two
signed classes corresponding to -6 modulo 27, after choosing a sign. -/
namespace ThreeCubesResearch.XS.Tri.Six

variable {x y z : Ternary} {j J r : ℕ} {n : ℤ}

theorem Row.state (t : Row x y z n J r) (hj : J≤j) :
    (3:ℤ)^r∣x.val j-x.val J ∧ (3:ℤ)^r∣y.val j-y.val J := by
  induction j,hj using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨u,_,m⟩ := t.motion hi
    have d : (3:ℤ)^r∣3^i*x.step i := by
      by_cases e : x.step i=0
      · simp [e]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (m e).1) _
    rw [x.next,y.next,u,mul_neg]
    constructor
    · convert! dvd_add ih.1 d using 1; ring
    · convert! dvd_sub ih.2 d using 1; ring

theorem Row.root (t : Row x y z n J r) :
    x.lim^3+y.lim^3+z.lim^3=n := by
  apply PadicInt.ext_of_toZModPow.mp
  intro d
  let i := J+d
  have hd : d ≤ i := by dsimp [i]; omega
  have dv : (3:ℤ)^d ∣ x.val i^3+y.val i^3+z.val i^3-n :=
    (pow_dvd_pow _ (by omega : d ≤ i+(r+1))).trans (t.good i (by dsimp [i]; omega))
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^d)).mpr (by simpa using dv)
  simp only [map_add,map_pow,map_intCast,x.read hd,y.read hd,z.read hd]
  push_cast at eq
  exact sub_eq_zero.mp eq

def Small (n : ℤ) (J : ℕ) : Prop :=
  ∃ a b c : ℤ, 2*|a|<3^J ∧ 2*|b|<3^J ∧ 2*|c|<3^J ∧ a^3+b^3+c^3=n

def Paired (n : ℤ) (J r : ℕ) : Prop :=
  ∃ a b c : ℤ, 2*|a|<3^J ∧ 2*|b|<3^J ∧ 2*|c|<3^J ∧ (3:ℤ)^r∣a-b ∧
    ∃ t : ℤ_[3], (n:ℤ_[3])=(a+3^(max J r)*t)^3+(b-3^(max J r)*t)^3+c^3

theorem Row.extract (t : Row x y z n J r) : Small n J ∨ Paired n J r := by
  have u := t.root
  have pair : x.lim+y.lim=(x.val J:ℤ_[3])+y.val J := by
    simpa using affine x y z 1 1 0 J (fun i hi => by simp [(t.motion hi).1])
  have hz : z.lim=(z.val J:ℤ_[3]) := by
    simpa using affine x y z 0 0 1 J (fun i hi => by simp [(t.motion hi).2.1])
  rw [hz] at u
  by_cases act : ∃ j≥J, x.step j≠0
  · obtain ⟨j,hj,a⟩ := act
    obtain ⟨_,h⟩ := (t.motion hj).2.2 a
    obtain ⟨p,q⟩ := t.state hj
    have d : (3:ℤ)^r∣x.val J-y.val J := by
      convert! dvd_add (dvd_sub h p) q using 1
      ring
    have g : (3:ℤ_[3])^(max J r)∣x.lim-x.val J := by
      rcases le_total r J with l|l
      · rw [max_eq_left l]; exact x.error J
      rw [max_eq_right l]
      have e := cast_dvd.mpr (t.state l).1
      rw [Int.cast_sub] at e
      simpa using dvd_add (x.error r) e
    obtain ⟨v,e⟩ := g
    right
    refine ⟨_,_,_,x.centered J,y.centered J,z.centered J,d,v,?_⟩
    rw [show x.lim=x.val J+3^max J r*v by linear_combination e,
      show y.lim=y.val J-3^max J r*v by linear_combination pair-e] at u
    exact u.symm
  · have fixed (i : ℕ) (hi : J ≤ i) : x.step i=0 := by
      by_contra f
      exact act ⟨i,hi,f⟩
    have hx : x.lim=(x.val J:ℤ_[3]) := by
      simpa using affine x y z 1 0 0 J (fun i hi => by simp [fixed i hi])
    have hy : y.lim=(y.val J:ℤ_[3]) := by linear_combination pair-hx
    rw [hx,hy] at u
    exact Or.inl ⟨_,_,_,x.centered J,y.centered J,z.centered J,by exact_mod_cast u⟩

theorem extract (hn : 27∣n+6) (hJ : 2≤J) (hr : 2≤r)
    (g : Strong n J (r+1)) : Small n J ∨ Paired n J r := by
  obtain ⟨x,y,z,h⟩ := g
  rcases ordered hn hJ hr h with t|t|t <;> exact t.extract

theorem frozen (hn : 27∣n+6) (hJ : 2≤J) (hr : 2≤r)
    (g : ∀ i ≥ J, (3:ℤ)^(i+(r+1))∣x.val i^3+y.val i^3+z.val i^3-n)
    (hj : J≤j) (low : j<r) : x.step j=0 ∧ y.step j=0 ∧ z.step j=0 := by
  have w {u v w : Ternary} (t : Row u v w n J r) :
      u.step j=0 ∧ v.step j=0 ∧ w.step j=0 := by
    obtain ⟨e,f,m⟩ := t.motion hj
    have a : u.step j=0 := by by_contra p; exact (not_le.mpr low) (m p).1
    simp [a,e,f]
  rcases ordered hn hJ hr g with t|t|t
  · exact w t
  · exact ⟨(w t).2.2,(w t).1,(w t).2.1⟩
  · exact ⟨(w t).2.1,(w t).2.2,(w t).1⟩

#print axioms extract
#print axioms frozen
end ThreeCubesResearch.XS.Tri.Six
