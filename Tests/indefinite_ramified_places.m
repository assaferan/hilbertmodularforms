// The indefinite method needs a quaternion algebra split at exactly one
// infinite place. With discriminant 1, quaternion_algebra ramified at the
// last two infinite places, which is right only in degree 3: in degree 5 it
// left three places split and HilbertCuspForms failed with "Invalid
// QuaternionOrder given". The algebra must now ramify at all infinite
// places but the first, in any degree. Indefinite spaces of degree 5 or
// more are still refused, since Magma's Fuchsian group data is
// inconsistent there.

import "ModFrmHil/hackobj.m" : quaternion_algebra;

R<x> := PolynomialRing(Rationals());
for f in [x^3 - 3*x - 1, x^5 - x^4 - 4*x^3 + 3*x^2 + 3*x - 1] do
  F := NumberField(f);
  ZF := Integers(F);
  A := quaternion_algebra(F, false, 1*ZF);
  fin, inf := FactoredDiscriminant(A);
  assert IsEmpty(fin);
  assert inf eq InfinitePlaces(F)[2 .. Degree(F)];
end for;

F := NumberField(x^5 - x^4 - 4*x^3 + 3*x^2 + 3*x - 1);
ZF := Integers(F);
M := HilbertCuspForms(F, Factorization(31*ZF)[1][1], [2, 2, 2, 2, 2]);
try
  _ := Dimension(M);
  failed := false;
catch e
  failed := true;
  assert "not reliable over fields of degree 5" in e`Object;
end try;
assert failed;
