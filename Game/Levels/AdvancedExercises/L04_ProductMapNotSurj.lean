import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 4
Title "直積を作る写像は一般には全射でない"

Introduction "
直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

全射でないことを示すには、一つ到達できない集合を見つければ十分です。
"

/-- 直積を作る写像は一般には全射でない。 -/
Statement : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  Hint (strict := true) "全射性を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "対角集合の原像となる二つの集合を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩`"
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  Hint (strict := true) "直積写像の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {S} ×ˢ {T} = TextII.diagonalTwo at {h}`"
  change S ×ˢ T = TextII.diagonalTwo at h
  Hint (strict := true) "対角二点の所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩`"
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  Hint (strict := true) "直積側の所属に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}] at {h00} {h11}`"
  rw [← h] at h00 h11
  Hint (strict := true) "成分を組み替える補助定理を使います。途中で使う `(false, true) ∈ {S} ×ˢ {T}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h01 := TextII.productCross {S} {T} false true false true {h00} {h11}`"
  have h01 := TextII.productCross S T false true false true h00 h11
  Hint (strict := true) "対角集合側に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {h01}`"
  rw [h] at h01
  Hint (strict := true) "交差点は対角集合に属さないので矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.diagonalTwoMissing {h01}`"
  exact TextII.diagonalTwoMissing h01

NewDefinition TextII.productMap
NewTheorem TextII.diagonalTwoMissing

Conclusion "
### 紙の証明
対角上にある二点だけの集合を取る。これが直積なら、二点の第一成分と第二成分を入れ替えて得られる点も入る。しかし交差した点は対角上にない。よってこの集合は像に入らない。
"
