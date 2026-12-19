import Game.Topics.Sets

World "Sets"
Level 24
Title "空集合は元ではない"

Introduction "
空集合の符号は、空集合そのものを一つの対象として扱うための符号です。第23問の包含と比べながら、A の二つの元に一致する候補があるか確かめましょう。
"

/-- 空集合は元ではない。 -/
Statement : TextII.Obj.empty ∉ TextII.mixedA := by
  Hint "`TextII.mixedA` の定義を開き、列挙された二つの元を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedA`"
  unfold TextII.mixedA
  Hint "追加された元との等号と残りの一点集合への所属を、二つの等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "非所属を示すため、この二つの等号のいずれかが成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらの候補と等しいかで分け、それぞれ矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with h1 | h2`"
  rcases h with h1 | h2
  Hint "空集合の符号と一番目の数の符号では形が異なります。等式の仮定を調べましょう。"
  Hint (hidden := true) "入力例　`cases {h1}`"
  cases h1
  Hint "二番目の数の符号ともコンストラクタが異なります。これで全候補を排除できます。"
  Hint (hidden := true) "入力例　`cases {h2}`"
  cases h2

Conclusion "
### 紙の証明
空集合を表す記号は、列挙したどの候補とも一致しません。したがってその記号は集合 A の元ではありません。空集合には元がないので、空集合が A の部分集合であることとは両立します。

### 紙で考える課題
A = {1, 2} とします。1 ∈ A、{1} ∈ A、{1} ⊆ A、∅ ⊆ A、∅ ∈ A の真偽を表にして、理由を書きましょう。ここでは数と集合を区別して扱う通常の数学の集合を考えます。Lean で対応する主張を書くときは第20〜24問のように `Obj` の符号と `Set TextII.Obj` を使い分けます。
"
