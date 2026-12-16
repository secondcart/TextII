import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 19
Title "分割から作る関係：推移性"

Introduction "
a と b を含む S、b と c を含む T は、最初から同じ名前ではありません。分割であることをどこで使うかが鍵です。
"

/-- 分割から作る関係：推移性。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  Hint (strict := true) "三つの元と二つの関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint (strict := true) "{a},{b} を含むブロック S を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨S, hS, ha, hb⟩`"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint (strict := true) "{b},{c} を含むブロック T を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hbc} with ⟨T, hT, hbT, hc⟩`"
  rcases hbc with ⟨T, hT, hbT, hc⟩
  Hint (strict := true) "{b} は双方に属するので分割の第二条件から {S}={T} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hST : {S} = {T} := {hP}.2.1 {S} {hS} {T} {hT} {b} {hb} {hbT}`"
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  Hint (strict := true) "{c} の所属先を {T} から {S} へ書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {hST}] at {hc}`"
  rw [← hST] at hc
  Hint (strict := true) "{a} と {c} が {S} に属することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{S}, {hS}, {ha}, {hc}⟩`"
  exact ⟨S, hS, ha, hc⟩

Conclusion "
### 紙の証明
b は S と T の共通の元なので、分割の条件から S = T です。したがって c も S に属します。a と c の共通のブロックとして S を選ぶことができ、推移性が従います。
"
