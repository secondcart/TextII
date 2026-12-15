import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 41
Title "演習25.1(6)：再帰規則だけで2+2=4"

Introduction "norm_num や omega に頼らず、加法の再帰規則を順に使って計算します。"

/-- 演習25.1(6)：再帰規則だけで2+2=4。 -/
Statement : TextII.addRec 2 2 = 4 := by
  Hint "2を後者を2回取った形に直します。"
  change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4
  Hint "後者の規則を2回、0の規則を1回使います。"
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

NewTheorem TextII.addRecSucc

Conclusion "演習25.1(6)：再帰規則だけで2+2=4を証明できました。"
