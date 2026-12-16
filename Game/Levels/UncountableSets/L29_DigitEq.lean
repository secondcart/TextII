import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 29
Title "数学的帰納法で全成分の一致を得る"

Introduction "数学的帰納法で全成分の一致を得る。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 数学的帰納法で全成分の一致を得る。 -/
Statement (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  Hint "基底段階の headEq と帰納段階の digitEqStep を Nat.rec で組み合わせます。列を固定せず、任意の列に適用できる帰納法の仮定を維持します。"
  Hint (hidden := true) "入力例：`exact Nat.rec (motive := fun k => ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a k = b k) TextII.headEq TextII.digitEqStep n`。変数名は画面に合わせてください。"
  exact Nat.rec (motive := fun k => ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a k = b k) TextII.headEq TextII.digitEqStep n

NewTheorem TextII.digitEqStep

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 基底段階の headEq と帰納段階の digitEqStep を Nat.rec で組み合わせます。列を固定せず、任意の列に適用できる帰納法の仮定を維持します。 Lean：`exact Nat.rec (motive := fun k => ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a k = b k) TextII.headEq TextII.digitEqStep n`"
