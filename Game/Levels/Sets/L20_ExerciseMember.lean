import Game.Topics.Sets

World "Sets"
Level 20
Title "数の所属"

Introduction "
A は数1と2の集合です。mixedA はこの二つの数の符号からなる集合です。まず元の命題の真偽を考えてから証明してください。
"

/-- 数の所属。 -/
Statement : TextII.Obj.num 1 ∈ TextII.mixedA := by
  Hint (strict := true) "mixedA は数 1 と数 2 を表す対象の集合です。調べる対象を一番目と比較します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedA]`"
  simp [TextII.mixedA]

NewDefinition TextII.mixedA

Conclusion "
### 紙の証明
数 1 を表す記号は、集合の定義で列挙された候補の一つです。よって所属が成立します。次に、1 と「1 だけからなる集合」を別々に調べると、この区別の意味が分かります。
"
