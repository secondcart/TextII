import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 26
Title "Schröder–Bernstein の定理"

Introduction "
第20問の単射性と第25問の全射性は、同じ写像について得られています。二方向の単射から、どの写像を選べば一つの全単射が得られますか。
"

/-- Schröder–Bernstein の定理。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  Hint "第20問と第25問に共通する写像を選び、全単射の条件を二つに分けましょう。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.sbMap {f} {g}, ?_, ?_⟩`"
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  Hint "証明済みの単射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sbInjective {f} {g} {hf}`"
  exact TextII.sbInjective f g hf
  Hint "証明済みの全射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sbSurjective {f} {g} {hg}`"
  exact TextII.sbSurjective f g hg

NewTheorem TextII.sbSurjective

Conclusion "
### 紙の証明
`A*` の内側で f を使い、外側では g の原像を一つ選ぶ写像を取ります。第20問により f の単射性からこの写像の単射性が、第25問により g の単射性から全射性が従います。したがって求める全単射が存在します。

この Lean の構成では排中律と古典的選択を使いました。g が単射なら外側の原像は一意です。数学ではその対応を順序対の集合として定義できるため、定理自体は選択公理を仮定せずに証明できます。

### 紙で考える課題
次の三つの場合で、A₀、A₁、`A*` を求めてください。構成した写像は各入力をどこへ送りますか。

1. A と B がともに {0, 1, 2} で、f と g はともに恒等写像です。
2. A と B がともに ℕ で、f(n) = n + 2、g(n) = n です。
3. A と B がともに ℕ で、f(n) = n + 1、g(n) = n + 2 です。今度は内側と外側の両方を調べましょう。
"
