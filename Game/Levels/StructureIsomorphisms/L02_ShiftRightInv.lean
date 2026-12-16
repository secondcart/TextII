import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 2
Title "1だけ移動する写像の右逆"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

ここで示すのは `n - 1 + 1 = n` です。
"

/-- 1だけ移動する写像の右逆。 -/
Statement (n : ℤ) : (n - 1) + 1 = n := by
  Hint (strict := true) "逆の順に操作しても元に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.shiftLeftInv

Conclusion "
### 証明を振り返る
先に 1 を引き、その結果に 1 を足すと指定した整数が得られます。どの整数にも移動前の原像があるため、全射性も分かります。
"
