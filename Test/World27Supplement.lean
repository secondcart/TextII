import Game.Topics.StructureIsomorphisms

open Set

namespace TextII

-- 構造を保存する条件と、その逆写像についての条件を比較する。
example (u v : EvenInt) : evenAddEquiv.symm (u + v) = evenAddEquiv.symm u + evenAddEquiv.symm v := by
  exact evenAddEquiv.symm.map_add u v

-- Equiv と AddEquiv と OrderIso を比較する。
#check shiftEquiv
#check shiftOrderIso
#check evenAddEquiv
#check AddEquiv.refl
#print axioms inversePreservesAdd
#print axioms noMulSurj
#print axioms noMonotoneSurj
#print axioms intEvenAddIso

end TextII
