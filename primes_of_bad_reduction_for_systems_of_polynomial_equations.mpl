
unprotect(D)
;


# ===============================================================
# Lemmas 
# ===============================================================


# ---------------------------------------------------------------
# Lemma 2.6 — GCD reduction modulo p
# ---------------------------------------------------------------
# INPUT
# ---------------------------------------------------------------
# dF, dG  Degree bounds for F and G
# hF, hG  Height bounds for F and G
# s       Number of variables
# ---------------------------------------------------------------
# OUTPUT
# ---------------------------------------------------------------
# Height bound for Delta_FG
# ---------------------------------------------------------------
Lemma2_6 := proc(dF, dG, hF, hG, s)
local
    h_DeltaFG :: algebraic;  # height bound for the GCD reduction integer Delta_FG
description "Compute the height bound for Lemma 2.6 (GCD)";
    # ------------------------------------------------------------
    # Compute the height bound for Delta_FG
    # ------------------------------------------------------------
    h_DeltaFG := (dF + dG)*ln(dF + dG) + dF*(hG + s*dG)
               + dG*(hF + s*dF) + 2*ln(s + 1)*dF*dG;
    h_DeltaFG := s*h_DeltaFG + 2*hF + hG;
    return h_DeltaFG;
end proc:




# ---------------------------------------------------------------
# Lemma 4.3 — Union Chow
# ---------------------------------------------------------------
# INPUT
# ---------------------------------------------------------------
# n       Ambient dimension
# r       Dimension of V1 and V2
# D1, D2  Degree bounds for V1 and V2
# H1, H2  Height bounds for V1 and V2
# ---------------------------------------------------------------
# OUTPUT
# ---------------------------------------------------------------
# Height bound for Delta_union
# ---------------------------------------------------------------
Lemma4_3 := proc(n, r, D1, D2, H1, H2)
local
    s              :: nonnegint,  # number of Chow form variables
    dF             :: nonnegint,  # degree bound for first GCD input
    dG             :: nonnegint,  # degree bound for second GCD input
    hF             :: algebraic,  # height bound for first GCD input
    hG             :: algebraic,  # height bound for second GCD input
    h_Delta_union0 :: algebraic,  # height bound for Delta0: product and derivative
    h_Delta_union1 :: algebraic,  # height bound for Delta1: CV1 and derivative
    h_Delta_union2 :: algebraic,  # height bound for Delta2: CV2 and derivative
    h_Delta_union  :: algebraic;  # output height bound
description "Compute the height bound for Lemma 4.3 (Union Chow)";
    # ------------------------------------------------------------
    # 1. GCD of P = CV1*CV2 and its partial derivative
    # ------------------------------------------------------------
    s := (n + 1)*(r + 1);
    dF := (r + 1)*(D1 + D2);
    dG := dF;
    hF := H1 + H2 + (r + 1)*ln(n + 2)*(D1 + D2)
        + ln((r + 1)*(n + 1) + 1)*(D1 + D2);
    hG := hF + ln(D1 + D2);
    h_Delta_union0 := Lemma2_6(dF, dG, hF, hG, s);
    # ------------------------------------------------------------
    # 2. GCD of CV1 and its partial derivative
    # ------------------------------------------------------------
    dF := (r + 1)*D1;
    dG := dF;
    hF := H1 + (r + 1)*ln(n + 2)*D1;
    hG := hF + ln(D1);
    h_Delta_union1 := Lemma2_6(dF, dG, hF, hG, s);
    # ------------------------------------------------------------
    # 3. GCD of CV2 and its partial derivative
    # ------------------------------------------------------------
    dF := (r + 1)*D2;
    dG := dF;
    hF := H2 + (r + 1)*ln(n + 2)*D2;
    hG := hF + ln(D2);
    h_Delta_union2 := Lemma2_6(dF, dG, hF, hG, s);
    # ------------------------------------------------------------
    # 4. Combined height bound
    # ------------------------------------------------------------
    h_Delta_union := simplify(expand(
        h_Delta_union0 + h_Delta_union1 + h_Delta_union2));
    return h_Delta_union;
end proc:









# ---------------------------------------------------------------
# INPUT
# ---------------------------------------------------------------
# H    Height bound for V
# r    Dimension of V
# D    Degree bound for V
# n    Ambient dimension
# ---------------------------------------------------------------
# OUTPUT
# ---------------------------------------------------------------
# Height bound for Generic_Projection_Chow(CV)
# ---------------------------------------------------------------
# Exact inequality:
# h_Generic_Projection_Chow_CV <=
#   H + (r+1)*D*(
#       ln(n+2)
#       + ln((r+1)*(n+1)+1)
#       + 2*ln((r+2)*n+1)
#     )
# ---------------------------------------------------------------
Lemma4_7 := proc(H, r, D, n)
local
    s                            :: nonnegint,  # number of variables in CV
    N                            :: nonnegint,  # number of variables in substitution polynomials
    Hprime                       :: algebraic,  # height bound for CV
    H_infinity_f_i               :: algebraic,  # height bound for polynomial being evaluated
    deg_g                        :: nonnegint,  # degree bound for polynomial being evaluated
    h_infinity                   :: nonnegint,  # height bound for substitution polynomials
    d                            :: posint,     # degree bound for substitution polynomials
    h_Generic_Projection_Chow_CV :: algebraic;  # output height bound
description "Compute the height bound for Lemma 4.7 (Generic Projection Chow)";
 Hprime := H + (r + 1)*D*ln(n + 2);
 s := (r + 1)*(n + 1);
 N := (r + 2)*n;
 H_infinity_f_i := Hprime;
 deg_g := (r + 1)*D;
 h_infinity := 0;
 d := 2;
 h_Generic_Projection_Chow_CV := simplify(
    expand(
        H_infinity_f_i + deg_g*(h_infinity + ln(s + 1) + ln(N + 1)*d)));
 return h_Generic_Projection_Chow_CV;
end proc:








Lemma4_9 := proc(n, r, d, D, h, H)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n, r
#    Ambient dimension and dimension of V
# d, h
#    Degree and height bounds for the polynomial G
# D, H
#    Degree and height bounds for the algebraic set V
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Upper bound on h(Delta_V_G_sep_H), ensuring that
# Separate Hypersurface Chow commutes with reduction modulo p
local
    Hprime            :: algebraic,    # height bound for the normalized Chow form CV
    Hprime_prime      :: algebraic,    # height bound for the derivatives of Pprime
    dF                :: algebraic,    # degree bound for the first GCD input
    dG                :: algebraic,    # degree bound for the second GCD input
    hF                :: algebraic,    # height bound for the first GCD input
    hG                :: algebraic,    # height bound for the second GCD input
    s                 :: algebraic,    # number of variables in the GCD computation
    h_Delta0          :: algebraic,    # height bound for denominator and leading coefficient conditions
    h_Delta1          :: algebraic,    # height bound ensuring gcd(Pprime,Gprime[Pprime]) reduces well
    h_Delta2          :: algebraic,    # height bound ensuring gcd(CV,dCV/dU00) remains 1
    h_Delta_V_G_sep_H :: algebraic;    # final height bound for Delta_V_G_sep_H
description "Compute the height bound for Lemma 4.9 (separation by hypersurfaces)";
    #------------------------------------------------------------
    # 0. Establish auxiliary height bounds
    #------------------------------------------------------------
    Hprime := H + (r+1)*D*ln(n+2);
    Hprime_prime := Hprime + r*D + ln(D);
    #------------------------------------------------------------
    # 1. Bound Delta0: denominators and leading coefficient
    #------------------------------------------------------------
    # Delta0 = c*g*lc(Gprime)
    h_Delta0 := Hprime + 2*h;
    #------------------------------------------------------------
    # 2. Bound Delta1: GCD of Pprime and Gprime[Pprime]
    #------------------------------------------------------------
    # Degree and height bounds for Pprime
    dF := (r+1)*D;
    hF := Hprime + r*D;
    # Degree and height bounds for Gprime[Pprime]
    dG := (r+1)*d*D;
    hG := h + d*(Hprime_prime + ln(n+2) + (r+1)*D*ln((r+1)*(n+2)));
    # Apply Lemma 2.6 with s1 = (r+1)*(n+2) variables
    s := (r+1)*(n+2);
    h_Delta1 := Lemma2_6(dF, dG, hF, hG, s);
    #------------------------------------------------------------
    # 3. Bound Delta2: GCD of CV and its partial derivative
    #------------------------------------------------------------
    # Degree and height bounds for CV and dCV/dU00
    dF := (r+1)*D;
    dG := (r+1)*D;
    hF := Hprime;
    hG := Hprime + ln(D);
    # Apply Lemma 2.6 with s2 = (r+1)*(n+1) variables
    s := (r+1)*(n+1);
    h_Delta2 := Lemma2_6(dF, dG, hF, hG, s);
    #------------------------------------------------------------
    # 4. Combine the height bounds
    #------------------------------------------------------------
    # Delta_V_G_sep_H = Delta0*Delta1*Delta2
    h_Delta_V_G_sep_H := h_Delta0 + h_Delta1 + h_Delta2;
    return simplify(expand(h_Delta_V_G_sep_H));
end proc:




















Lemma4_11 := proc(n, r, q, DV, HV, DW, HW)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n
#    Ambient dimension
# r, q
#    Dimensions of the algebraic sets V and W
# DV, HV
#    Degree and height bounds for V
# DW, HW
#    Degree and height bounds for W
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Upper bound on h(Delta_V_W_sep), ensuring that
# Separate Chow commutes with reduction modulo p
local
    HVprime           :: algebraic,    # height bound for the normalized Chow form CV
    HWprime           :: algebraic,    # height bound for the normalized Chow form CW
    HVprime_prime     :: algebraic,    # height bound for the derivatives of Pprime
    HG                :: algebraic,    # height bound for Generic Projection Chow(CW)
    dF                :: algebraic,    # degree bound for the first GCD input
    dG                :: algebraic,    # degree bound for the second GCD input
    hF                :: algebraic,    # height bound for the first GCD input
    hG                :: algebraic,    # height bound for the second GCD input
    s                 :: algebraic,    # number of variables in the GCD computation
    h_Delta0          :: algebraic,    # height bound for denominator and leading coefficient conditions
    h_Delta1          :: algebraic,    # height bound ensuring gcd(Pprime,Gprime[Pprime]) reduces well
    h_Delta2          :: algebraic,    # height bound ensuring gcd(CV,dCV/dU00) remains 1
    h_Delta_V_W_sep   :: algebraic;    # final height bound for Delta_V_W_sep
description "Compute the height bound for Lemma 4.11 (separation of algebraic sets)";
    #------------------------------------------------------------
    # 0. Establish auxiliary height bounds
    #------------------------------------------------------------
    HVprime := HV + (r+1)*DV*ln(n+2);
    HWprime := HW + (q+1)*DW*ln(n+2);
    HVprime_prime := HVprime + r*DV + ln(DV);
    HG := HW + (q+1)*DW*(ln(n+2) + ln((q+1)*(n+1)+1) + 2*ln((q+2)*n+1));
    #------------------------------------------------------------
    # 1. Bound Delta0: denominators and leading coefficient
    #------------------------------------------------------------
    h_Delta0 := HVprime + HWprime + HG;
    #------------------------------------------------------------
    # 2. Bound Delta1: GCD of Pprime and Gprime[Pprime]
    #------------------------------------------------------------
    # Degree and height bounds for Pprime
    dF := (r+1)*DV;
    hF := HVprime + r*DV;
    # Degree and height bounds for Gprime[Pprime]
    dG := ((r+1)*DV + q+1)*DW;
    s := (q+1)*n + (r+1)*(n+2);
    hG := HG + DW*(HVprime_prime + ln(n+2) + (r+1)*DV*ln(s+1));
    # sharper bound? ********************************************
    # hG := HG + DW*(HVprime_prime + ln(n+2)
    #                + (r+1)*DV*ln((r+1)*(n+2)+1));
    # ***********************************************************
    # Apply Lemma 2.6 with N = (q+1)*n + (r+1)*(n+2) variables
    h_Delta1 := Lemma2_6(dF, dG, hF, hG, s);
    #------------------------------------------------------------
    # 3. Bound Delta2: GCD of CV and its partial derivative
    #------------------------------------------------------------
    # Degree and height bounds for CV and dCV/dU00
    dF := (r+1)*DV;
    dG := (r+1)*DV;
    hF := HVprime;
    hG := HVprime + ln(DV);
    # Apply Lemma 2.6 with NV = (r+1)*(n+1) variables
    s := (r+1)*(n+1);
    h_Delta2 := Lemma2_6(dF, dG, hF, hG, s);
    #------------------------------------------------------------
    # 4. Combine the height bounds
    #------------------------------------------------------------
    # Delta_V_W_sep = Delta0*Delta1*Delta2
    h_Delta_V_W_sep := h_Delta0 + h_Delta1 + h_Delta2;
    return simplify(expand(h_Delta_V_W_sep));
end proc:































Lemma4_13 := proc(n, r, DV, HV, hF)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n, r
#    Ambient dimension and dimension of V
# DV, HV
#    Degree and height bounds for the algebraic set V
# hF
#    Height bound for the polynomial F
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Upper bound on h(Delta_VF_Chow), ensuring that
# Degree d Chow form commutes with reduction modulo p
local
    Hprime             :: algebraic,    # height bound for the normalized Chow form CV
    d1                 :: algebraic,    # degree bound for the GCD inputs
    s                  :: algebraic,    # number of variables
    h_Delta0           :: algebraic,    # height bound for Delta0
    h_Delta1           :: algebraic,    # height bound for Delta1
    h_Delta_VF_Chow    :: algebraic;    # final height bound
description "Compute the height bound for Lemma 4.13";
Hprime := HV + (r + 1)*DV*ln(n + 2);
d1 := (r + 1)*DV;
s := (r + 1)*(n + 1);
h_Delta0 := Hprime + hF;
h_Delta1 := Lemma2_6(d1, d1, Hprime, Hprime + ln(DV), s);
h_Delta_VF_Chow := h_Delta0 + h_Delta1;
return simplify(expand(h_Delta_VF_Chow));
end proc:










Lemma4_18 := proc(n, r, dF, hF, DV, HV)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n, r
#    Ambient dimension and dimension of V
# dF, hF
#    Degree and height bounds for F
# DV, HV
#    Degree and height bounds for V
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Upper bound on h(Delta_VF_intersection), ensuring that
# Intersection Chow commutes with reduction modulo p
local
    DW                     :: algebraic,  # degree bound for W
    HW                     :: algebraic,  # height bound for W
    HWprime                :: algebraic,  # height bound for normalized Chow form of W
    dW                     :: algebraic,  # degree bound for Chow form of W
    s                      :: algebraic,  # number of Chow variables
    h_Delta_VF_Chow        :: algebraic,  # bound from Lemma 4.13
    h_Delta_1              :: algebraic,  # leading coefficient of Q
    h_Delta_2              :: algebraic,  # multiplicities of factors of Q
    h_Delta_3              :: algebraic,  # GCD of Chow form of W and derivative
    h_Delta_VF_intersection :: algebraic; # final bound
description "Compute the height bound for Lemma 4.18 (Intersection)";
DW := dF*DV;
HW := dF*HV + hF*DV + n*dF*DV*ln(n+1);
HWprime := HW + r*DW*ln(n+2);
dW := r*DW;
s := r*(n+1);
h_Delta_VF_Chow := Lemma4_13(n, r, DV, HV, hF);
h_Delta_1 := dF*HV + hF*DV + (r+1)*dF*DV*ln(n+1);
h_Delta_2 := DW*ln(DW);
h_Delta_3 := Lemma2_6(dW, dW, HWprime, HWprime+ln(DW), s);
h_Delta_VF_intersection := h_Delta_VF_Chow + h_Delta_1 + h_Delta_2 + h_Delta_3;
return simplify(expand(h_Delta_VF_intersection));
end proc:


Lemma4_18(n, r, dF, hF, DV, HV):







# ===============================================================
# Main: bounding Delta' 
# ===============================================================

# ---------------------------------------------------------------
# subroutines
# ---------------------------------------------------------------


Proposition5_4 := proc(h_Delta_sep_H, h_Delta_int, h_Delta_union, h_Delta_sep, n, s)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# h_Delta_sep_H  Generic height bound for separation by a hypersurface
# h_Delta_int    Generic height bound for intersection
# h_Delta_union  Generic height bound for union
# h_Delta_sep    Generic height bound for separation of algebraic sets
# n              Number of variables
# s              Number of input polynomials
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Upper bound on h(Delta) from Proposition 5.4
#------------------------------------------------------------
local
    h_Delta_i,  # height bound for one iteration of the outer loop
    h_Delta;    # combined height bound for Delta
    # ------------------------------------------------------------
    # 1. Combine the bounds for the four operations in one iteration
    # ------------------------------------------------------------
    h_Delta_i := (n+1)*(h_Delta_sep_H + h_Delta_int + h_Delta_union)
               + n*(n+1)/2*h_Delta_sep;
    # ------------------------------------------------------------
    # 2. Combine the bounds over all s iterations
    # ------------------------------------------------------------
    h_Delta := ln(2) + s*h_Delta_i;
    return simplify(expand(h_Delta));
end proc:






SimplifyBound := proc(expr)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# expr
#    Height bound expressed in D, H, and r
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Height bound after substituting the uniform degree and
# height bounds from Lemma 5.5 and setting r = n
local
    tmp :: algebraic;    # bound after successive substitutions
tmp := simplify(eval(expr, D = 2*d^(n + 1)));
tmp := simplify(eval(tmp, H = 5*h*n*d^(n + 1)*ln(n + 1)));
tmp := simplify(eval(tmp, r = n));
return tmp;
end proc:












#------------------------------------------------------------
# Bounds for the change of variables
#------------------------------------------------------------
# h_delta
#    Height bound for the integer delta controlling the
#    admissibility of the change of variables
# hprime
#    Height bound for the transformed input polynomials
# Hprime
#    Height bound for the transformed intermediate varieties
M := 12*n^2*d^(2*n+2)+1:
h_delta := n*ln(M)+n/2*ln(n):
hhat := h+d*(n*ln(M)+n/2*ln(n)+2*ln(n+2)):
Hhat := H+(n+1)*D*(ln(M)+5*ln(n+1)):
# -----------------------------------------------------


#------------------------------------------------------------
# Final inequality for Theorem 1.1
#------------------------------------------------------------
h_Delta_sep_H := Lemma4_9(n,r,d,D,hhat,Hhat):
h_Delta_int := Lemma4_18(n,r,d,hhat,D,Hhat):
h_Delta_union := Lemma4_3(n,r,D,D,Hhat,Hhat):
h_Delta_sep := Lemma4_11(n,r,r,D,Hhat,D,Hhat):


# Combine the bounds using Proposition 5.4
h_Delta := Proposition5_4(h_Delta_sep_H, h_Delta_int, h_Delta_union, h_Delta_sep, n,s):

# Substitute the uniform degree and height bounds from Lemma 5.5
h_Delta := SimplifyBound(h_Delta):

# Include the change-of-variables integer: Delta_prime = delta*Delta
h_Delta_prime := h_Delta + h_delta:
h_Delta_prime:
















# ===============================================================
# Experiments 
# ===============================================================

# ---------------------------------------------------------------
# Subroutines
# ---------------------------------------------------------------

height_bound_U_SOMBRA_et_al := proc(n, s, d, h)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n  Number of variables
# s  Number of input polynomials
# d  Degree bound for the input polynomials
# h  Height bound for the input polynomials
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Numerical height bound from D'Andrea et al.
#------------------------------------------------------------
local
    C1,  # coefficient of d^(3*n+1)*h
    C2;  # coefficient of d^(3*n+2)
    C1 := 11*n + 4;
    C2 := (55*n + 99)*log((2*n + 5)*s);
    return evalf(C1 * d^(3*n + 1) * h + C2 * d^(3*n + 2));
end proc:


height_bound_Delta_prime := proc(h_Delta_prime_val, n_val, s_val, d_val, h_val)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# h_Delta_prime_val  Symbolic height bound for Delta_prime
# n_val              Number of variables
# s_val              Number of input polynomials
# d_val              Degree bound for the input polynomials
# h_val              Height bound for the input polynomials
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Numerical height bound for Delta_prime
#------------------------------------------------------------
local
    tmp;  # intermediate expression and numerical height bound
    # ------------------------------------------------------------
    # 1. Substitute the numerical values of the parameters
    # ------------------------------------------------------------
    tmp := subs(
        n = n_val,
        s = s_val,
        d = d_val,
        h = h_val,
        h_Delta_prime_val
    );
    # ------------------------------------------------------------
    # 2. Evaluate the resulting expression numerically
    # ------------------------------------------------------------
    tmp := eval(tmp);
    tmp := evalf(tmp);
    return tmp;
end proc:



height_bound_inequality := proc(n, s, d, h)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n  Number of variables
# s  Number of input polynomials
# d  Degree bound for the input polynomials
# h  Height bound for the input polynomials
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Numerical height bound for Delta_prime from the inequality
# given in the appendix
#------------------------------------------------------------
local
    P3,  # coefficient of D^3
    P2,  # coefficient of D^2
    P1,  # coefficient of D
    P0;  # constant coefficient
    # ------------------------------------------------------------
    # 1. Compute the coefficients of the inequality
    # ------------------------------------------------------------
    P3 := n*(n+1)^3*(
        (35/4)*n*h*ln(n+2)
        +(77/2)*(n+1)*ln(n+2)
        +7*(n+1)^2*ln(d)
        +13*(n+1)^3
    );
    P2 := n*(n+1)^3*(5*d^2+19*d+68)*h*ln(n+2)
        +(n+1)^4*(34*d^2+77*d+291)*ln(n+2)
        +2*(n+1)^5*(4*d^2+7*d+27)*ln(d)
        +(n+1)^6*(5*d^2+22*d+26);
    P1 := (n+1)^3*(5*d+4)*h*ln(n+2)
        +62*d*n*(n+1)^3*ln(n+2)
        +14*d*n*(n+1)^4*ln(d)
        +25*d^2*n*(n+1)^3;
    P0 := 4*h
        +2*d*(11*n+4)*ln(n+2)
        +8*d*n*(n+1)*ln(d)
        +d*(4*n+1);
    # ------------------------------------------------------------
    # 2. Compute the height bound for Delta_prime
    # ------------------------------------------------------------
    return evalf(
        1+s*(n+1)*(
            8*P3*d^(3*n+3)
            +4*P2*d^(2*n+2)
            +2*P1*d^(n+1)
            +P0
        )
        +11/2*n*ln(n+2)
        +2*n*(n+1)*ln(d)
    );
end proc:



# bounds := proc(n, s, d, h)
# #------------------------------------------------------------
# # INPUT
# #------------------------------------------------------------
# # n  Number of variables
# # s  Number of input polynomials
# # d  Degree bound for the input polynomials
# # h  Height bound for the input polynomials
# #------------------------------------------------------------
# # OUTPUT
# #------------------------------------------------------------
# # Numerical height bounds A and B, and their ratio B/A
# #------------------------------------------------------------
# local
#     A,  # height bound from D'Andrea et al.
#     B;  # height bound for Delta_prime computed using Maple
#     # ------------------------------------------------------------
#     # 1. Compute the two numerical height bounds
#     # ------------------------------------------------------------
#     A := height_bound_U_SOMBRA_et_al(n, s, d, h);
#     B := height_bound_Delta_prime(h_Delta_prime, n, s, d, h);
#     # ------------------------------------------------------------
#     # 2. Return the bounds and their ratio
#     # ------------------------------------------------------------
#     return A, B, B/A;
# end proc:



bounds := proc(n, s, d, h)
#------------------------------------------------------------
# INPUT
#------------------------------------------------------------
# n  Number of variables
# s  Number of input polynomials
# d  Degree bound for the input polynomials
# h  Height bound for the input polynomials
#------------------------------------------------------------
# OUTPUT
#------------------------------------------------------------
# Numerical height bounds A, B, C, and ratios B/A and C/A
#------------------------------------------------------------
local
    A,  # height bound from D'Andrea et al.
    B,  # height bound for Delta_prime computed using Maple
    C;  # height bound from the appendix inequality
    # ------------------------------------------------------------
    # 1. Compute the three numerical height bounds
    # ------------------------------------------------------------
    A := height_bound_U_SOMBRA_et_al(n, s, d, h);
    B := height_bound_Delta_prime(h_Delta_prime, n, s, d, h);
    C := height_bound_inequality(n, s, d, h);
    # ------------------------------------------------------------
    # 2. Return the bounds and their ratios
    # ------------------------------------------------------------
    return A, B, C, B/A, C/A;
end proc:







