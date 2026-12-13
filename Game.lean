import Game.Levels.Propositions
import Game.Levels.Connectives
import Game.Levels.Implications

Title "Lean 4で学ぶ集合・論理・数学基礎"
Introduction "
### このゲームについて
『Lean 4で学ぶ数学の証明』（TextI）の続編です。数学科の新入生を主な対象として、大学数学の基礎となる論理、集合、写像をLean 4で学んでいきます。この版は第1回「命題と真理値」、第2回「否定・連言・選言」、第3回「含意と同値」を収録しています。

前作で学んだ `intro`、`exact`、`constructor`、`rcases`、`use` などの操作を復習しながら、数学の表現の意味を丁寧に考えます。前作の学習を推奨しますが、別の教科書を持っていなくても、このゲームの説明を読んで進められます。

### 証明画面の使い方
`⊢` の右がゴール、上が変数や仮定です。Typewriterでタクティクを1行ずつ実行します。複数ゴールは先頭から順番に証明します。ヒントの変数名は実際の画面に合わせてください。
Execute は実行、Retry はやり直し、Next hint は次のヒントです。最後にクリア表示を確認しましょう。
"
Conclusion "第1〜3回をクリアしました。命題と変数の意味、論理記号、対偶、必要十分条件を説明できるようにしましょう。"
Info "Chatには説明とヒント、TacticsとTheoremsには利用可能な操作や定理が表示されます。前作と同様、Typewriterで一手ずつ証明を進めましょう。"
Languages "en"
CaptionShort "命題・論理・集合をLean 4で学ぶ"
CaptionLong "数学の命題と変数の意味を読み解き、証明する日本語の学習ゲームです。"

Dependency Propositions → Connectives
Dependency Connectives → Implications

MakeGame
