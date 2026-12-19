import Game.Topics.Sets

World "Sets"
Level 20
Title "数の所属"

Introduction "
A は数 1 と 2 の集合です。`TextII.mixedA` はこの二つの数の符号からなる集合です。まず元の命題の真偽を考えてください。第16・17問の方法で、元がどの候補に一致するか説明しましょう。
"

/-- 数の所属。 -/
Statement : TextII.Obj.num 1 ∈ TextII.mixedA := by
  Hint "`TextII.mixedA` の定義を開き、列挙された二つの元を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedA`"
  unfold TextII.mixedA
  Hint "追加された元との等号と残りの一点集合への所属を、二つの等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "A の定義から、調べる数と等しい候補を選びましょう。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "今の等号では両辺が同じ符号です。反射性を使いましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.mixedA

Conclusion "
### 紙の証明
数 1 を表す記号は、集合の定義で列挙された候補の一つです。よって所属が成立します。次に、1 と「1 だけからなる集合」を別々に調べると、この区別の意味が分かります。
"
