import Game.Levels.Quantifiers.L01_Universal
import Game.Levels.Quantifiers.L02_UniversalApply
import Game.Levels.Quantifiers.L03_ExistsWitness
import Game.Levels.Quantifiers.L04_ExistsApply
import Game.Levels.Quantifiers.L05_UniqueExists
import Game.Levels.Quantifiers.L06_RestrictedForall
import Game.Levels.Quantifiers.L07_RestrictedExists
import Game.Levels.Quantifiers.L08_ForallExists
import Game.Levels.Quantifiers.L09_ExistsForallFalse
import Game.Levels.Quantifiers.L10_SwapForall
import Game.Levels.Quantifiers.L11_SwapExists
import Game.Levels.Quantifiers.L12_NotBoundedForall
import Game.Levels.Quantifiers.L13_NotBoundedExists
import Game.Levels.Quantifiers.L14_EmptyForall
import Game.Levels.Quantifiers.L15_EmptyExists
import Game.Levels.Quantifiers.L16_NestedNegation
import Game.Levels.Quantifiers.L17_AdditiveInverse
import Game.Levels.Quantifiers.L18_NegatedInverseFalse
import Game.Levels.Quantifiers.L19_NotForall
import Game.Levels.Quantifiers.L20_NotExists
import Game.Levels.Quantifiers.L21_SquareNegation
import Game.Levels.Quantifiers.L22_NoMaximumNegation
import Game.Levels.Quantifiers.L23_NoMaximumWitness
import Game.Levels.Quantifiers.L24_PushNegation
import Game.Levels.Quantifiers.L25_SequenceNegation

World "Quantifiers"
Title "第4回　量化記号"
Introduction "
「どの人にも相談相手がいる」と「全員に共通の相談相手がいる」は同じ意味でしょうか。

一人ずつ相手を選んでよいのか、全員の相手を先に一人決めるのか。`∀` と `∃` の順番に注目すると、この違いを式にできます。第8・9問では、実数の大小で同じ違いを確かめます。

条件を満たす元の範囲を集合に限ったり、文全体を否定したりすると、選べるものはどう変わるでしょうか。最後に、数列がある値に収束するという文を否定します。

第9・18・25問には、クリア後に紙で考える課題があります。[第4回の解説](https://github.com/secondcart/TextII/blob/main/docs/world04.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 誰を先に決めるか

一人ずつ別の相談相手を選べても、全員に共通の相談相手がいるとは限りません。第8・9問でも、`∀ x : ℝ, ∃ y : ℝ, y > x` では x に応じて y を選べますが、`∃ y : ℝ, ∀ x : ℝ, y > x` では一つの y がすべての実数 x より大きくなければなりません。

### 否定を外側から読む

変数の順序と範囲を保ち、外側から `∀` と `∃` を入れ替えて、最後に条件を否定します。第25問で収束を否定すると、ある正の誤差 ε に対して、どの開始番号 N を選んでも、`n ≥ N` で誤差が ε 以上の項が見つかります。

### 排中律を使う向き

第12問で「すべてが満たすわけではない」から反例の存在を導くときは、`by_contra` を二度使いました。第19問の型全体での法則も、この向きで排中律を使います。反例から全称命題を否定する向きと、第13・20問の存在命題の否定は、排中律を使わずに示せます。

次の第5回「恒真式と推論」では、推論が成り立たないことを示す反例を真理値表から探します。
"
