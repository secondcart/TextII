import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 41
Title "再帰規則だけで2+2=4"

Introduction "
第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

norm_num や omega に頼らず、加法の再帰規則を順に使って計算します。
"

/-- 再帰規則だけで2+2=4。 -/
Statement : TextII.addRec 2 2 = 4 := by
  Hint (strict := true) "後者の規則を2回、0の規則を1回使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]`"
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]

NewTheorem TextII.addRecSucc

Conclusion "
### 紙の証明
第二引数の後者を一つずつ外すと、2+2 は 2+1 の後者、2+1 は 2+0 の後者である。2+0 は 2 だから、後者を二度取って 4 を得る。
"
