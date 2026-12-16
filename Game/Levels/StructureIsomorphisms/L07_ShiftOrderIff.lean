import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 7
Title "順序の保存と反映"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

式を整理して `x + 1 ≤ y + 1 ↔ x ≤ y` という形で考えてみましょう。
"

/-- 順序の保存と反映。 -/
Statement (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  Hint (strict := true) "順序同型には両方向の含意が必要です。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} + 1 ≤ {y} + 1 ↔ {x} ≤ {y}`"
  change x + 1 ≤ y + 1 ↔ x ≤ y
  Hint (strict := true) "整数の順序を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.shiftMonotone

Conclusion "
### 証明を振り返る
変換後の不等式から両辺の 1 を引けば、もとの不等式に戻ります。順方向の保存と逆方向の反映がそろいました。
"
