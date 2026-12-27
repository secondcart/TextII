import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 28
Title "有理数の加法は代表元によらない"

Introduction "
第26・27問をどの順につなげると、二つの分数を同時に取り替えた結果を比べられますか。
"

/-- 有理数の加法は代表元によらない。 -/
Statement (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  Hint "第21問の推移性を使います。第一項だけを替えた和を中間に置きましょう。"
  Hint (hidden := true) "入力例　`apply TextII.ratRelTrans _ (TextII.ratAddPair {p'} {q}) _`"
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  Hint "最初の和と中間の和は第二項が共通です。第26問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.ratAddLeft {p} {p'} {q} {hp}`"
  exact TextII.ratAddLeft p p' q hp
  Hint "中間の和と最後の和は第一項が共通です。第27問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.ratAddRight {p'} {q} {q'} {hq}`"
  exact TextII.ratAddRight p' q q' hq

NewTheorem TextII.ratAddRight

Conclusion "
### 証明を振り返る
第一項を替えてから第二項を替えると、それぞれの段階で和の同値性が保たれます。推移性により、最初と最後の和は同じ類です。
"
