import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 22
Title "分数 1/2 と 2/4 は同じ類に入る"

Introduction "
第19〜21問で同値関係がそろいました。1/2 と 2/4 のように、約分前後で異なる組を同じ数として扱えるでしょうか。

`TextII.frac a b hb` は分母の証明 `hb` を持つ組、`TextII.mkRat` はその組を商型 `TextII.MyRat` の元にする写像です。
"

/-- 分数 1/2 と 2/4 は同じ類に入る。 -/
Statement : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  Hint "第5問の整数と同じく、`Quotient.sound` で代表元の関係を目標にします。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "二つの分子と相手の分母を掛けた整数の等式に読み替えます。"
  Hint (hidden := true) "入力例　`change (1 : ℤ) * 4 = 2 * 2`"
  change (1 : ℤ) * 4 = 2 * 2
  Hint "二つの積を計算して確かめます。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.MyRat TextII.frac TextII.ratSetoid TextII.mkRat
NewTheorem TextII.ratRelTrans

Conclusion "
### 紙の証明
1 × 4 = 2 × 2 なので、(1, 2) と (2, 4) は同値です。同値な代表元の類は等しいため、1/2 と 2/4 は同じ有理数を表します。
"
