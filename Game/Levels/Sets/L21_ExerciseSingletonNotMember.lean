import Game.Topics.Sets

World "Sets"
Level 21
Title "一点集合は元ではない"

Introduction "
A の元は数の符号だけです。一点集合の符号は `num` コンストラクタで作られた対象と異なります。
"

/-- 一点集合は元ではない。 -/
Statement : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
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
  Hint "最初の候補は数の符号です。仮定した等号は異なるコンストラクタ同士を結んでいませんか。"
  Hint (hidden := true) "入力例　`cases {h1}`"
  cases h1
  Hint "残る候補も数の符号です。外側のコンストラクタを比較しましょう。"
  Hint (hidden := true) "入力例　`cases {h2}`"
  cases h2

Conclusion "
### 紙の証明
数 1 を表す記号と、数 1 を一点集合に入れた記号は異なります。列挙されたどの元も後者に一致しないため、この一点集合を表す記号は含まれません。
"
