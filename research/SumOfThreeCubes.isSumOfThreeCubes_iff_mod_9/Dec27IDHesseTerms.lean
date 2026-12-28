import Dec27IDHesse

/-! Algebra underlying the asymptotic argument for a fixed multiple of the Hesse factor. -/

namespace ThreeCubesResearch.IDHesse

variable {n L D E S a b c h u : ℚ}

theorem equation (he : D*E = n*L^3+1) (hs : 3*S*L = D^2-E)
    (ha : h*a = S*L-D+1) (ha0 : a ≠ 0) (hh : h ≠ 0)
    (hab : a+b+c = 2*S) (hn : S^3-n = 3*a*b*c) (hu : h^2*u = 9*c) :
    3*((D^2-E)^2+3*(D-1)*(D^2-E)+9*(D^2+D+1)) +
    u*L^2*(3*((L-2*h)*(D^2-E)-3*L*(D-1))+h^3*u*L) = 0 := by
  let F := (D^2-E)^2+3*(D-1)*(D^2-E)+9*(D^2+D+1)
  have hf : 9*L^3*(S^3-n)=(S*L-D+1)*F := by
    dsimp [F]
    linear_combination 9*he + ((S*L-D+1)*(D^2-E+3*S*L+3*(D-1))-9*D)*hs
  have hf' : h*F=27*L^3*b*c := by
    apply mul_left_cancel₀ ha0
    linear_combination F*ha + 9*L^3*hn - hf
  have hm : 3*((L-2*h)*(D^2-E)-3*L*(D-1))+h^3*u*L = -9*h*L*b := by
    linear_combination -3*(L-2*h)*hs - 9*L*ha + h*L*hu + 9*h*L*hab
  rw [hm]
  apply mul_left_cancel₀ hh
  change h * (3*F + _) = _
  linear_combination 3*hf' - 9*L^3*b*hu

section
variable {R : Type*} [CommRing R] {P H G α δ : R}

theorem principal_part (eq : P*(H*G-3*(α-α^2)-δ*P) =
    G^2+3*(α-α^2)*G+9*(α^2+α^3+α^4)) :
    G*(H^3*P-H^2*G-3*α*H*(H+1)-δ) =
    3*(α-α^2)*H*(H*P-G) - 3*α^2*H*(H+1)*G + 9*H^2*(α^2+α^3+α^4) +
      δ*((H*P-G)*(H*P+G)+G*(G-1)) := by
  linear_combination H^2*eq

end

#print axioms equation
#print axioms principal_part

end ThreeCubesResearch.IDHesse
