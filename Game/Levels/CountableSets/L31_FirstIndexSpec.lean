import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 31
Title "最初の番号に対応する値"

Introduction "最初の番号に対応する値。各段階で仮定とゴールの対応を確認しましょう。"

/-- 最初の番号に対応する値。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  Hint "等号条件の決定可能性を古典論理で用意します。"
  classical
  Hint "最初の番号をNat.findに展開します。"
  unfold TextII.firstIndex
  Hint "最小の番号も指定された値を取ります。"
  exact Nat.find_spec (he a)

NewDefinition TextII.firstIndex
NewTheorem Nat.find_spec TextII.pairsCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
