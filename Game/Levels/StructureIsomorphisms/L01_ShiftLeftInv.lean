import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 1
Title "1だけ移動する写像の左逆"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

ここで示すのは `n + 1 - 1 = n` です。
"

/-- 1だけ移動する写像の左逆。 -/
Statement (n : ℤ) : (n + 1) - 1 = n := by
  Hint (strict := true) "1を足した後で1を引くと元に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
整数を 1 だけ増やしてから 1 引くと、出発した整数に戻ります。この向きの復元式は平行移動の単射性を保証します。
"
