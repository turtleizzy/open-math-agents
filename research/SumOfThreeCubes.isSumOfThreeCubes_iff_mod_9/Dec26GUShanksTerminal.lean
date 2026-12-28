import Dec26GUShanksPowers
import Dec26GUShanksPrime

/-! Large integral rows from signed terminal divisors. -/
namespace ThreeCubesResearch.GUShanks
open GURec

private theorem abs_le_divisor {a b : ℤ} (nb : b≠0) (h : a∣b) : |a|≤|b| := by
  obtain ⟨v,rfl⟩ := h
  exact Int.le_of_dvd (abs_pos.mpr nb) ⟨|v|,abs_mul a v⟩

variable {A B E d x : ℤ}

private theorem growth (hd : 3≤d) (he : |E|<d) (sgn : 0<E*(A*B))
    (db : d^3∣B) (e : 1+A*B=E*x) : 3*|A|<x := by
  have ne := left_ne_zero_of_mul sgn.ne'
  have nab := right_ne_zero_of_mul sgn.ne'
  have ap : 1≤|A| := by have h := abs_pos.mpr (left_ne_zero_of_mul nab);omega
  have lower : d^3≤|B| := by
    have h := abs_le_divisor (right_ne_zero_of_mul nab) db
    rwa [abs_of_pos (show 0<d^3 from pow_pos (by omega) _)] at h
  have large : 3*|E|+2≤|B| := by
    have g : 9≤d^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right g (show 0≤d by omega)]
  have gap : 3*|A| * |E|+1 < |A*B| := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left large (show 0≤|A| by omega)]
  apply lt_of_mul_lt_mul_right _ (abs_nonneg E)
  rcases lt_or_gt_of_ne ne with en|ep
  · have ab : A*B<0 := neg_of_mul_pos_right sgn en.le
    rw [abs_of_neg ab,abs_of_neg en] at gap
    rw [abs_of_neg en]
    nlinarith
  have ab : 0<A*B := pos_of_mul_pos_right sgn ep.le
  rw [abs_of_pos ab,abs_of_pos ep] at gap
  rw [abs_of_pos ep]
  nlinarith

private theorem finish (hd : 3≤d) (he : |E|<d) (sgn : 0<E*(A*B))
    (db : d^3∣B) (e : 1+A*B=E*x) :
    Tall ⟨A,B,x,1,E+B*x^2⟩ ∧ 3*|A|<x := by
  have g := growth hd he sgn db e
  have s := abs_nonneg A
  refine ⟨⟨?_,?_,?_,?_,by change (0:ℤ)<1;decide,?_,.inr ?_⟩,g⟩
  · change (E+B*x^2)*x*1=B*x^3+1^3+A*B
    linear_combination -e
  · exact ⟨0,1,by simp⟩
  · exact ⟨E,-1,by change E*x+ -1*(A*B)=1; linear_combination -e⟩
  · exact ⟨1,0,by simp⟩
  · change 1≤x
    omega
  change |A|<x
  omega

variable {M : ℕ} {n : ℤ}

theorem deep_rows (hm : M≠0) (hn : n≠0) (k : ℕ) (r H : ℤ) :
    ∃ (d E : ℤ) (p : State ℤ) (R L : ℤ), 3≤d ∧ H<d ∧
      d ≡ r [ZMOD (M:ℤ)] ∧ E ≡ 1 [ZMOD (M:ℤ)] ∧ Tall p ∧
      p.a=n ∧ p.b=n*d^3 ∧ (p.go (3*k+2)).x=1 ∧ (p.go (3*k+2)).y=E ∧
      3*|n*d^3|<p.x ∧ L*R*p.x=d^3*R^3+p.x^3+n ∧ R*p.y=p.x^3+n ∧
      n*d^3*R=p.l*p.x-p.y^2 ∧ IsCoprime R p.x ∧ IsCoprime R n ∧ p.x^2<R := by
  obtain ⟨a,b,oa,ob,e⟩ := tail_powers k
  obtain ⟨d,E,h,he,sgn,hd,er,x,hx⟩ := terminal_divisor hm hn ob a r (max H 2)
  let q := (init n d).go (3*k+1)
  obtain ⟨(eq : q.a*q.b=n^a*d^b),da,db⟩ := e n d
  have dp : 0<d := by omega
  have sign : 0<E*(q.a*q.b) := by
    rw [eq,←mul_assoc]
    apply mul_pos _ (by positivity)
    rcases mul_pos_iff.mp sgn with ⟨ep,np⟩|⟨en,nn⟩
    · exact mul_pos ep (by positivity)
    apply mul_pos_of_neg_of_neg en
    have u : 0<(-n)^a := pow_pos (by omega) _
    rw [oa.neg_pow] at u
    omega
  rw [←eq] at hx
  obtain ⟨t,big⟩ := finish (show 3≤d by omega) he sign db hx
  have bound := abs_le_divisor (left_ne_zero_of_mul (right_ne_zero_of_mul sign.ne')) da
  have nb : n*d^3≠0 := mul_ne_zero hn (pow_ne_zero 3 dp.ne')
  obtain ⟨⟨A,B,g,z,m⟩,ht,eA,eB,tail,lo⟩ := pull (p:=init n d) hn nb (3*k+1) t rfl rfl
  change A=n at eA
  change B=n*d^3 at eB
  subst A B
  obtain ⟨R,L,level,ex,el,em,cp,cn,lt,_⟩ := back hn (pow_ne_zero 3 dp.ne') ht
  refine ⟨d,E,_,R,L,by omega,by omega,hd,er,ht,rfl,rfl,?_,?_,?_,level,ex,?_,cp,cn,lt⟩
  · rw [show 3*k+2=3*k+1+1 by omega,State.go,tail]
    rfl
  · rw [show 3*k+2=3*k+1+1 by omega,State.go,tail]
    change (E+q.b*x^2)*1-q.b*x^2=E
    ring
  · change x+((3*k+1:ℕ):ℤ)≤g at lo
    change 3*|n*d^3|<g
    omega
  change n*d^3*R=m*g-z^2
  linear_combination -d^3*R*ex-z*el+g*em

#print axioms deep_rows
end ThreeCubesResearch.GUShanks
