import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 25
Title "分母 0 を許すと推移性が壊れる"

Introduction "
第23・24問のつながりから、両端の (1, 1) と (2, 1) も関係を持つと言えるでしょうか。第21問で消した因子に注目してください。
"

/-- 分母 0 を許すと推移性が壊れる。 -/
Statement : ¬ TextII.RelTrans TextII.rawRatRel := by
  Hint "推移性があると仮定し、両端に何を要求するか調べましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第23・24問の二つの関係に `{h}` を使い、両端の関係に名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {h} (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond`"
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  Hint "`{he}` の型を、両端だけの交差積の等式に直します。"
  Hint (hidden := true) "入力例　`change (1 : ℤ) * 1 = 1 * 2 at {he}`"
  change (1 : ℤ) * 1 = 1 * 2 at he
  Hint "両辺を計算し、その等式が成立し得るか確かめます。"
  Hint (hidden := true) "入力例　`norm_num at {he}`"
  norm_num at he

NewTheorem TextII.rawRatSecond

Conclusion "
### 紙の証明
(1, 1) と (0, 0)、(0, 0) と (2, 1) の間ではそれぞれ交差積が一致します。推移性があれば 1 × 1 = 1 × 2 となり、矛盾します。中央の分母が 0 なので第21問の消去ができません。

### 紙で考える課題
分母に 0 を許すと、なぜ (0, 0) を介してどんな二組でもつながるのでしょうか。第23・24問の両端の組を比べた後、第21問でどの因子を消していたかを式で示し、分母の制限が推移性をどう回復するか説明してください。
"
