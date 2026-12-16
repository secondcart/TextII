import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 19
Title "分割から作る関係：推移性"

Introduction "a,b が S に属し、b,c が T に属すると仮定します。b が共通の元なので分割の第二条件から S=T となります。"

/-- 分割から作る関係：推移性。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  Hint "三つの元と二つの関係を仮定します。"
  Hint (hidden := true) "入力例：`intro a b c hab hbc`。変数名は画面に合わせてください。"
  intro a b c hab hbc
  Hint "a,b を含むブロック S を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨S, hS, ha, hb⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "b,c を含むブロック T を取り出します。"
  Hint (hidden := true) "入力例：`rcases hbc with ⟨T, hT, hbT, hc⟩`。変数名は画面に合わせてください。"
  rcases hbc with ⟨T, hT, hbT, hc⟩
  Hint (strict := true) "b は双方に属するので分割の第二条件から S=T を得ます。"
  Hint (hidden := true) "入力例：`have hST : S = T := hP.2.1 S hS T hT b hb hbT`。変数名は画面に合わせてください。"
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  Hint "c の所属先を T から S へ書き換えます。"
  Hint (hidden := true) "入力例：`rw [← hST] at hc`。変数名は画面に合わせてください。"
  rw [← hST] at hc
  Hint "a と c が S に属することを示します。"
  Hint (hidden := true) "入力例：`exact ⟨S, hS, ha, hc⟩`。変数名は画面に合わせてください。"
  exact ⟨S, hS, ha, hc⟩


Conclusion "共通の元が二つのブロックを結び付けました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 三つの元と二つの関係を仮定します。 Lean：`intro a b c hab hbc`\n2. 仮定を分解し、必要な証人や条件を取り出す。 a,b を含むブロック S を取り出します。 Lean：`rcases hab with ⟨S, hS, ha, hb⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 b,c を含むブロック T を取り出します。 Lean：`rcases hbc with ⟨T, hT, hbT, hc⟩`\n4. 後で利用する中間結果を証明する。 b は双方に属するので分割の第二条件から S=T を得ます。 Lean：`have hST : S = T := hP.2.1 S hS T hT b hb hbT`\n5. 等式または同値を用いて書き換える。 c の所属先を T から S へ書き換えます。 Lean：`rw [← hST] at hc`\n6. 得られた証明を現在の結論に適用する。 a と c が S に属することを示します。 Lean：`exact ⟨S, hS, ha, hc⟩`"
