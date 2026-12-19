import Game.Topics.Sets

World "Sets"
Level 18
Title "混合集合：二重の一点集合は元ではない"

Introduction "
二重の一点集合の符号は `TextII.mixedC` の二つの元のどちらとも異なります。`Obj` の異なるコンストラクタは等しくなく、`single` 同士の等号は中身の等号に帰着します。第5回第18問で使った `cases` は、等式の仮定にも使えます。等式がこれらの性質と矛盾する場合、`cases h` でその枝を閉じられます。
"

/-- 混合集合：二重の一点集合は元ではない。 -/
Statement : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  Hint "`TextII.mixedC` の定義を開き、列挙された二つの元を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedC`"
  unfold TextII.mixedC
  Hint "追加された元との等号と残りの一点集合への所属を、二つの等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "非所属を示すため、この二つの等号のいずれかが成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらの候補と等しいかで分け、それぞれ矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with h1 | h2`"
  rcases h with h1 | h2
  Hint "最初の等式では、外側のコンストラクタが異なります。この等式の可能性を調べましょう。"
  Hint (hidden := true) "入力例　`cases {h1}`"
  cases h1
  Hint "次の等式では外側はともに single です。中身まで比較して矛盾するか確かめましょう。"
  Hint (hidden := true) "入力例　`cases {h2}`"
  cases h2

Conclusion "
### 証明を振り返る
`TextII.mixedC` に挙げた元は `TextII.Obj.num 1` と `TextII.Obj.single (TextII.Obj.num 1)` です。二重の一点集合の符号は前者と外側のコンストラクタが異なります。後者との等号を仮定しても、外側の `single` を取り除くと、一重の一点集合の符号と数の符号が等しいことになり矛盾します。Lean の `cases` はこれらの等号から矛盾する枝を処理します。
"
