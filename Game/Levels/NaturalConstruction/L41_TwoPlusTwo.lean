import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 41
Title "演習25.1(6)：再帰規則だけで2+2=4"

Introduction "norm_num や omega に頼らず、加法の再帰規則を順に使って計算します。"

/-- 演習25.1(6)：再帰規則だけで2+2=4。 -/
Statement : TextII.addRec 2 2 = 4 := by
  Hint "2を後者を2回取った形に直します。"
  Hint (hidden := true) "入力例：`change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4`。変数名は画面に合わせてください。"
  change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4
  Hint "後者の規則を2回、0の規則を1回使います。"
  Hint (hidden := true) "入力例：`rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]`。変数名は画面に合わせてください。"
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

NewTheorem TextII.addRecSucc

Conclusion "演習25.1(6)：再帰規則だけで2+2=4を証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 2を後者を2回取った形に直します。 Lean：`change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4`\n2. 等式または同値を用いて書き換える。 後者の規則を2回、0の規則を1回使います。 Lean：`rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]`"
