import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 4
Title "直積を作る写像は一般には全射でない"

Introduction "
どんな点の集まりも、第一成分の集合と第二成分の集合の直積で表せるでしょうか。

`TextII.productMap` は組 `(S, T)` に `S ×ˢ T` を対応させます。`Bool × Bool` で第1〜3問の結果をつなぎましょう。
"

/-- 直積を作る写像は一般には全射でない。 -/
Statement : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  Hint "どの部分集合にも原像があると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "成分を取り替えると点が外に出てしまう集合に、全射性 `{hf}` を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩`"
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  Hint "`{h}` の左辺を、取り出した二つの集合の直積として書きましょう。"
  Hint (hidden := true) "入力例　`change {S} ×ˢ {T} = TextII.diagonalTwo at {h}`"
  change S ×ˢ T = TextII.diagonalTwo at h
  Hint (strict := true) "第2問から対角線上の二点の所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩`"
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  Hint "`{h}` を逆向きに使って、二点の所属先を直積に直しましょう。"
  Hint (hidden := true) "入力例　`rw [← {h}] at {h00} {h11}`"
  rw [← h] at h00 h11
  Hint (strict := true) "第1問の組み替えを行うと、どの点が直積に入りますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h01 := TextII.productCross {S} {T} false true false true {h00} {h11}`"
  have h01 := TextII.productCross S T false true false true h00 h11
  Hint "`{h01}` の所属先を対角集合に戻します。"
  Hint (hidden := true) "入力例　`rw [{h}] at {h01}`"
  rw [h] at h01
  Hint "第3問で示した非所属に `{h01}` を渡しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.diagonalTwoMissing {h01}`"
  exact TextII.diagonalTwoMissing h01

NewDefinition TextII.productMap
NewTheorem TextII.diagonalTwoMissing

Conclusion "
### 紙の証明
全射だとすると、対角集合はある `S ×ˢ T` と一致します。`(false, false)` と `(true, true)` が入るので、第1問から `(false, true)` も入ります。これは第3問と矛盾します。
"
