import Dec30CBScreenOrbit
import Dec30NXHIff
import Dec30CBReflectDirect

/-! The bounded criterion applies to all levels of absolute value greater than one. Every success gives a full grid. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect.Screen

open NX.Toric Turn
open scoped Classical

set_option maxHeartbeats 2500000

section Test

variable {n k a b c d : ℤ} {s : ℕ}

def Start (n k : ℤ) := ∃ a b c d : ℤ, Row n a b c d ∧ Primitive a b c ∧ d≠0 ∧
  a=k*d ∧ Full (3*n) a b c d

def Pass (n k : ℤ) :=
  k≠0 ∧ |k|^3≤64*|n|^2 ∧
  ∃ s : ℕ, s< k.natAbs ∧ AtThree k s ∧
  ∃ a b c : ℤ, |a|≤8*|n| ∧ |b|≤3*|n| ∧ |c|≤4*|n| ∧ |b|≤|c| ∧
    a+b+c=n ∧ a^2=k^3*b*c ∧ IsCoprime b c ∧ Pair n b c ∧
    ∃ l : ℕ, l<(width s)^2 ∧ Sound s ((turn n k)^[l] (b,c))

theorem limit (g : Box n k a b c) (u : |n|≠1) (i : k≠0) : |k|^3≤64*|n|^2 := by
  have h := congrArg abs g.conic
  rw [abs_pow,abs_mul,abs_mul,abs_pow] at h
  have b1 := Int.one_le_abs (g.ne u)
  have c1 := Int.one_le_abs (g.swap.ne u)
  have j : |k|^3≤|a|^2 := by
    rw [h]
    exact (le_mul_of_one_le_right (by positivity) b1).trans
      (le_mul_of_one_le_right (by positivity) c1)
  apply j.trans
  convert pow_le_pow_left₀ (abs_nonneg a) (g.bounds i).1 2 using 1
  ring

theorem Start.pass (p : Start n k) (u : |n|≠1) : Pass n k := by
  obtain ⟨a,b,c,d,r,g,v,e,h⟩ := p
  have i : k≠0 := by intro t;exact h.1.1 (by rw [e,t,zero_mul])
  obtain ⟨s,j,f⟩ := split_three i
  have w := of_row r g v e
  let P (b c : ℤ) := Pair n b c ∧ Visible n k s (b,c)
  have q : P b c := ⟨⟨first h.2.1.2,first h.2.2.2⟩,
    visible w f (third h.2.1.2) (third h.2.2.2)⟩
  have r (a b c) (m : Entry n k a b c) (l : P b c) : P b (c+2*a+k^3*b) := by
    have t := l.2.next
    rw [turn_eq m] at t
    exact ⟨l.1.flip m,t.swap⟩
  obtain ⟨A,B,C,y,z,x⟩ := reduce (P:=P) (fun _ _ h => ⟨h.1.swap,h.2.swap⟩) r w q
  obtain ⟨t,m,l⟩ := y.bounds i
  exact ⟨i,limit y u i,s,j,f,A,B,C,t,m,l,y.ordered,y.level,y.conic,y.cop,z,x.bound⟩

theorem Pass.start (p : Pass n k) (u : |n|≠1) : Start n k := by
  obtain ⟨i,-,s,-,-,a,b,c,-,-,-,-,f,g,q,r,l,-,h⟩ := p
  have y : Entry n k a b c := ⟨f,g,primitive q⟩
  obtain ⟨A,z,v⟩ := r.iterate y l
  obtain ⟨d,w,j,e⟩ := existence z i u
  exact ⟨A,_,_,d,w,z.prim,j,e,from_pair w z v h.1.lift h.2.lift i u⟩

theorem iff_pass (u : |n|≠1) : Start n k ↔ Pass n k :=
  ⟨fun p => p.pass u,fun p => p.start u⟩

theorem iff_some (u : |n|≠1) :
    (∃ a b c d : ℤ, Row n a b c d ∧ Primitive a b c ∧ d≠0 ∧ d∣a ∧ Full (3*n) a b c d) ↔
    ∃ k : ℤ, |k|^3≤64*|n|^2 ∧ Pass n k := by
  constructor
  · rintro ⟨a,b,c,d,r,g,v,⟨k,t⟩,h⟩
    have p : Start n k := ⟨a,b,c,d,r,g,v,t.trans (mul_comm _ _),h⟩
    exact ⟨k,(p.pass u).2.1,p.pass u⟩
  rintro ⟨k,-,p⟩
  obtain ⟨a,b,c,d,r,g,v,e,h⟩ := p.start u
  exact ⟨a,b,c,d,r,g,v,⟨k,e.trans (mul_comm _ _)⟩,h⟩

#print Start
#print Pass
#print axioms iff_pass
#print axioms iff_some

end Test

section Sign

open Function

variable {n k a b c d q : ℤ} {p : ℤ×ℤ} {s : ℕ}

def Track (n q : ℤ) (p : ℤ×ℤ) :=
  0<q*p.1 ∧ 0<q*p.2 ∧ -2*(q*p.1)≤ q*(n-p.1-p.2)

theorem Track.step (t : Track n q p) (i : 1<k) :
    Track n q (turn n k p) ∧
      q*(n-(turn n k p).1-(turn n k p).2)<0 := by
  have e : 8≤k^3 := (by decide : (8:ℤ)≤2^3).trans (pow_le_pow_left₀ (by decide)
    (by omega : (2:ℤ)≤k) _)
  obtain ⟨u,v,w⟩ := t
  have y := mul_le_mul_of_nonneg_right e u.le
  dsimp only [Track,turn]
  exact ⟨⟨by linarith,u,by linarith⟩,by linarith⟩

theorem Track.negative (t : Track n q p) (i : 1<k) {j : ℕ} (h : 0<j) :
    let r := (turn n k)^[j] p
    (n-r.1-r.2)*r.1<0 := by
  have H (l : ℕ) : Track n q ((turn n k)^[l] p) := by
    induction l with
    | zero => exact t
    | succ l ih => rw [iterate_succ_apply'];exact (ih.step i).1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  dsimp only
  rw [iterate_succ_apply']
  obtain ⟨r,b⟩ := (H l).step i
  exact neg_of_mul_neg_right (by convert mul_neg_of_neg_of_pos b r.1 using 1;ring) (sq_nonneg q)

theorem Track.returned (w : Entry n k a b c) (i : 1<k) (y : Pair n b c)
    (v : Sound s (b,c)) (d : |n|≠1) (z : 0≤a*b) :
    ∃ A B C, Entry n k A B C ∧ Pair n B C ∧ Sound s (B,C) ∧ A*B<0 := by
  have h : 0<b*c := by
    apply pos_of_mul_pos_right _ (by positivity : 0≤k^3)
    rw [←mul_assoc,←w.conic]
    exact sq_pos_of_ne_zero (w.an d (by omega))
  have t : Track n b (b,c) := by
    have f : 0<b*b := by rw [←sq];exact sq_pos_of_ne_zero (w.ne d)
    refine ⟨f,h,?_⟩
    dsimp only
    rw [←w.level]
    linarith
  obtain ⟨m,j,-,e⟩ := period n k s (b,c)
  have u := e m
  rw [Nat.mod_self] at u
  have q := t.negative i j
  obtain ⟨A,l,r⟩ := y.iterate w m
  refine ⟨A,_,_,l,r,v.transport u.symm,?_⟩
  dsimp only at q
  rwa [show n-((turn n k)^[m] (b,c)).1-((turn n k)^[m] (b,c)).2=A
    by linear_combination -l.level] at q

def Dense (n : ℤ) := Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c)

theorem dense (z : n≠0) (p : Mixed n a b c d) (h : Full (3*n) a b c d) : Dense n := by
  rw [←scale_one] at h
  unfold Dense
  rw [←scale_one]
  exact local_grid_of z p h

theorem dense_of (z : n≠0) (w : Entry n k a b c) (i : k≠0) (u : |n|≠1) (p : Pair n b c)
    (g : Sound s (b,c)) (j : k<0 ∨ (0<k ∧ a*b<0)) : Dense n := by
  obtain ⟨d,r,v,e⟩ := existence w i u
  obtain ⟨x,y,h⟩ := from_pair r w p g.1.lift g.2.lift i u
  rcases j with l|⟨l,f⟩
  · have sign : a*d<0 := by
      rw [e,mul_assoc,←sq]
      exact mul_neg_of_neg_of_pos l (sq_pos_of_ne_zero v)
    obtain ⟨i,j,h',t⟩ := w.prim
    exact dense z ⟨⟨by linear_combination r.level,by linear_combination r.cube⟩,
      ⟨h',j,i,by linear_combination t⟩,v,sign⟩ (a:=c) (b:=b) ⟨h,y,x⟩
  have sign : b*d<0 := by
    apply neg_of_mul_neg_right _ l.le
    rw [show k*(b*d)=a*b by rw [e];ring]
    exact f
  exact dense z (a:=a) (b:=c) ⟨⟨w.swap.level,by linear_combination r.cube⟩,
    w.swap.prim,v,sign⟩ ⟨x,h,y⟩

#print axioms Track.returned
#print axioms dense_of

end Sign

section Grid

variable {n k a b c x : ℤ}

theorem residues (h : Local 3 x) : x%9=0 ∨ x%9=1 ∨ x%9=8 := by
  obtain ⟨t,v⟩ := h 2
  rw [show (3:ℤ)^2=9 by decide] at v
  rcases (show t%3=0 ∨ t%3=1 ∨ (-t)%3=1 by omega) with i|i|i
  · obtain ⟨q,e⟩ : 3∣t := by omega
    have j : 9∣t^3 := ⟨3*q^3,by rw [e];ring⟩
    omega
  · have j := Degree42.cube_one i
    unfold Int.ModEq at j
    omega
  have j := Degree42.cube_one i
  rw [show (-t)^3= -(t^3) by ring] at j
  unfold Int.ModEq at j
  omega

theorem one_level (r : Entry n 1 a b c) (u : a%9=1) (v : b%9=1) (w : c%9=1) :
    n%27=3 := by
  obtain ⟨i,q⟩ : 9∣a-1 := by omega
  obtain ⟨j,g⟩ : 9∣b-1 := by omega
  obtain ⟨l,h⟩ : 9∣c-1 := by omega
  have t := r.conic
  rw [show a=1+9*i by omega,show b=1+9*j by omega,show c=1+9*l by omega] at t
  have z : 27∣n-3 := ⟨i+3*(i^2-j*l),by linear_combination -t-r.level+q+g+h⟩
  omega

theorem one_dense (z : n≠0) (p : Start n 1) : Dense n := by
  obtain ⟨a,b,c,d,r,g,i,e,h⟩ := p
  apply regular_grid z (r.residues h)
  have y := of_row r g i e
  have l := r.level
  have j := residues (third h.1.2)
  have s := residues (third h.2.1.2)
  have t := residues (third h.2.2.2)
  intro u
  unfold Exceptional at u
  rcases show n%9=3 ∨ n%9=6 by omega with m|m
  · have v := one_level y (by omega) (by omega) (by omega)
    omega
  have v := one_level y.neg (by omega) (by omega) (by omega)
  omega

theorem Pass.grid (p : Pass n k) (z : n≠0) (u : |n|≠1) : Dense n := by
  by_cases j : k=1
  · subst k
    exact one_dense z (p.start u)
  obtain ⟨i,-,s,-,-,a,b,c,-,-,-,-,f,g,q,r,l,-,h⟩ := p
  have y : Entry n k a b c := ⟨f,g,primitive q⟩
  obtain ⟨A,w,v⟩ := r.iterate y l
  rcases lt_or_gt_of_ne i with m|m
  · exact dense_of z w i u v h (Or.inl m)
  rcases lt_or_ge (A*((turn n k)^[l] (b,c)).1) 0 with b|b
  · exact dense_of z w i u v h (Or.inr ⟨m,b⟩)
  obtain ⟨x,y,z',W,V,H,T⟩ := Track.returned w (by omega) v h u b
  exact dense_of z W i u V H (Or.inr ⟨m,T⟩)

#print Dense
#print axioms one_dense
#print axioms Pass.grid

end Grid

end ThreeCubesResearch.Bridge.Reflect.Screen
end
