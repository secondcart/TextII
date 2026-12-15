import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 29
Title "数学的帰納法で全成分の一致を得る"

Introduction "数学的帰納法で全成分の一致を得る。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 数学的帰納法で全成分の一致を得る。 -/
Statement (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  Hint "基底段階の headEq と帰納段階の digitEqStep を Nat.rec で組み合わせます。列を固定せず、任意の列に適用できる帰納法の仮定を維持します。"
  exact Nat.rec (motive := fun k => ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a k = b k) TextII.headEq TextII.digitEqStep n

NewTheorem TextII.digitEqStep

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
