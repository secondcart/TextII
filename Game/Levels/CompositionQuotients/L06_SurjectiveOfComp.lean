import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 6
Title "合成が全射なら最後が全射"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

合成が到達する値は最後の写像も到達する値です。
"

/-- 合成が全射なら最後が全射。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  Hint (strict := true) "任意の出力 c を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro c`"
  intro c
  Hint (strict := true) "合成の全射性から入力 a を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} {c} with ⟨a, ha⟩`"
  rcases h c with ⟨a, ha⟩
  Hint (strict := true) "{g} の定義域に属する {f} {a} を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{f} {a}, ?_⟩`"
  refine ⟨f a, ?_⟩
  Hint (strict := true) "合成の値の等号 {ha} を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.injectiveOfComp

Conclusion "
### 紙の証明
任意の c を取ると、合成が全射なので g(f(a)) = c となる a が存在します。そこで f(a) を g の入力に選びます。これが求める c の原像です。
"
