package br.com.chess.game.chess;

import br.com.chess.game.boardgame.Board;
import br.com.chess.game.boardgame.Piece;
import br.com.chess.game.boardgame.Position;
import br.com.chess.game.chess.exceptions.ChessException;
import br.com.chess.game.chess.utils.Color;
import br.com.chess.game.pieces.*;

import java.security.InvalidParameterException;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;

// CONCLUÍDO

public class ChessMatch {
    private /*@ spec_public nullable @*/ ChessPiece enPassantVulnerable;
    private /*@ spec_public nullable @*/ ChessPiece promoted;
    private /*@ spec_public @*/ Board board;
    private /*@ spec_public @*/ Integer turn;
    private /*@ spec_public @*/ Color currentPlayer;
    private /*@ spec_public @*/ boolean check;
    private /*@ spec_public @*/ boolean checkMate;

    private /*@ spec_public @*/ List<Piece> piecesOnTheBoard = new ArrayList<>();
    private /*@ spec_public @*/ List<Piece> capturedPieces = new ArrayList<>();

    /*@ public invariant board != null;
    @ public invariant board.getRows() == 8 && board.getColumns() == 8;
    @ public invariant turn != null && turn >= 1;
    @ public invariant currentPlayer == Color.WHITE || currentPlayer == Color.BLACK;
    @ public invariant piecesOnTheBoard != null && capturedPieces != null;
    @ public invariant checkMate ==> check;
    @*/

    //@ public initially turn == 1;
    //@ public initially currentPlayer == Color.WHITE;
    //@ public initially !check && !checkMate;
    //@ public initially enPassantVulnerable == null && promoted == null;
    //@ public initially piecesOnTheBoard.size() == 32;
    //@ public initially capturedPieces.isEmpty();

    //@ public constraint board == \old(board);
    //@ public constraint piecesOnTheBoard == \old(piecesOnTheBoard);
    //@ public constraint capturedPieces == \old(capturedPieces);
    //@ public constraint turn >= \old(turn);
    //@ public constraint \old(checkMate) ==> checkMate;

    /*@ public normal_behavior
    @ ensures \result == turn;
    @*/
    public /*@ spec_pure @*/ Integer getTurn() {
        return turn;
    }

    /*@ public normal_behavior
    @ ensures \result == currentPlayer;
    @*/
    public /*@ spec_pure @*/ Color getCurrentPlayer() {
        return currentPlayer;
    }

    /*@ public normal_behavior
    @ ensures \result == check;
    @*/
    public /*@ pure @*/ boolean isCheck() {
        return check;
    }

    /*@ public normal_behavior
    @ ensures \result == checkMate;
    @*/
    public /*@ pure @*/ boolean isCheckMate() {
        return checkMate;
    }

    /*@ public normal_behavior
    @ ensures \result == enPassantVulnerable;
    @*/
    public /*@ spec_pure nullable @*/ ChessPiece getEnPassantVulnerable() {
        return enPassantVulnerable;
    }

    /*@ public normal_behavior
    @ ensures \result == promoted;
    @*/
    public /*@ spec_pure nullable @*/ ChessPiece getPromoted() {
        return promoted;
    }

    /*@ public normal_behavior
    @ ensures board != null;
    @ ensures board.getRows() == 8;
    @ ensures board.getColumns() == 8;
    @ ensures turn == 1;
    @ ensures currentPlayer == Color.WHITE;
    @ ensures !check && !checkMate;
    @ ensures enPassantVulnerable == null && promoted == null;
    @ ensures piecesOnTheBoard.size() == 32;
    @ ensures capturedPieces.isEmpty();
    @*/
    public ChessMatch() {
        this.board = new Board(8, 8);
        turn = 1;
        currentPlayer = Color.WHITE;
        //@ assert board != null && board.getRows() == 8 && board.getColumns() == 8;
        initialSetup();
        //@ assert piecesOnTheBoard.size() == 32;
    }

    /*@ public normal_behavior
    @ requires board != null;
    @ requires board.getRows() >= 0 && board.getColumns() >= 0;
    @ requires (\forall int i; 0 <= i && i < board.getRows();
    @ (\forall int j; 0 <= j && j < board.getColumns();
    @ board.piece(i, j) == null || board.piece(i, j) instanceof ChessPiece));
    @ assignable \nothing;
    @ ensures \result != null;
    @ ensures \result.length == board.getRows();
    @ ensures (\forall int i; 0 <= i && i < board.getRows();
    @ \result[i] != null && \result[i].length == board.getColumns());
    @ ensures (\forall int i; 0 <= i && i < board.getRows();
    @ (\forall int j; 0 <= j && j < board.getColumns();
    @ \result[i][j] == board.piece(i, j)));
    @*/
    public /*@ spec_pure nullable @*/ ChessPiece[][] getPieces() {
        /*@ nullable @*/ ChessPiece[][] mat = new ChessPiece[board.getRows()][board.getColumns()];
        /*@ loop_invariant 0 <= i && i <= board.getRows();
        @ loop_invariant (\forall int r; 0 <= r && r < i;
        @ (\forall int c; 0 <= c && c < board.getColumns();
        @ mat[r][c] == board.piece(r, c)));
        @ loop_modifies mat[*][*];
        @ decreases board.getRows() - i;
        @*/
        for (int i = 0; i < board.getRows(); i++) {
            /*@ loop_invariant 0 <= j && j <= board.getColumns();
            @ loop_invariant (\forall int c; 0 <= c && c < j;
            @ mat[i][c] == board.piece(i, c));
            @ loop_modifies mat[i][*];
            @ decreases board.getColumns() - j;
            @*/
            for (int j = 0; j < board.getColumns(); j++) {
                mat[i][j] = (ChessPiece) board.piece(i, j);
            }
        }
        return mat;
    }

    /*@ public normal_behavior
    @ requires sourcePosition != null && targetPosition != null;
    @ requires board != null && currentPlayer != null;
    @ assignable promoted, check, checkMate, enPassantVulnerable,
    @ currentPlayer, turn, board.*, piecesOnTheBoard.*, capturedPieces.*;
    @
    @ // 1. O jogador que realizou o movimento não pode terminar em xeque
    @ ensures !testCheck(\old(currentPlayer));
    @
    @ // 2. Promoção: ocorre se, e somente se, um peão atingir a linha 0 (brancas) ou 7 (pretas)
    @ ensures (\old(board.piece(sourcePosition.toPosition())) instanceof Pawn &&
    @ ((\old(currentPlayer) == Color.WHITE && targetPosition.toPosition().getRow() == 0) ||
    @ (\old(currentPlayer) == Color.BLACK && targetPosition.toPosition().getRow() == 7)))
    @ <==> (promoted != null);
    @
    @ // 3. Atualização de xeque e xeque-mate para o oponente
    @ ensures check == testCheck(opponent(\old(currentPlayer)));
    @ ensures checkMate == testCheckMate(opponent(\old(currentPlayer)));
    @
    @ // 4. Progressão de turno (só avança se não houver xeque-mate)
    @ ensures !checkMate ==> (currentPlayer == opponent(\old(currentPlayer)) && turn == \old(turn) + 1);
    @ ensures checkMate ==> (currentPlayer == \old(currentPlayer) && turn == \old(turn));
    @
    @ // 5. Regra do En Passant (peão movendo 2 casas na vertical)
    @ ensures (\old(board.piece(sourcePosition.toPosition())) instanceof Pawn &&
    @ (targetPosition.toPosition().getRow() == sourcePosition.toPosition().getRow() - 2 ||
    @ targetPosition.toPosition().getRow() == sourcePosition.toPosition().getRow() + 2))
    @ ? (enPassantVulnerable == board.piece(targetPosition.toPosition()))
    @ : (enPassantVulnerable == null);
    @
    @ // 6. Retorno da peça capturada (pode ser null caso a casa estivesse vazia)
    @ ensures \result == null || \result instanceof ChessPiece;
    @
    @ also
    @
    @ public exceptional_behavior
    @ requires sourcePosition != null && targetPosition != null;
    @ assignable board.*, piecesOnTheBoard.*, capturedPieces.*;
    @ signals_only ChessException;
    @*/
    public /*@ nullable @*/ ChessPiece performChessMove(ChessPosition sourcePosition, ChessPosition targetPosition) {
        Position source = sourcePosition.toPosition();
        Position target = targetPosition.toPosition();
        validateSourcePosition(source);
        validateTargetPosition(source, target);
        Piece capturedPiece = makeMove(source, target);
        if (testCheck(currentPlayer)) {
            undoMove(source, target, capturedPiece);
            throw new ChessException("Você não pode se colocar em check");
        }
        //@ assert !testCheck(currentPlayer);
        ChessPiece movedPiece = (ChessPiece)board.piece(target);
        //@ assert movedPiece != null;

        //#specialmove promotion
        promoted = null;
        if(movedPiece instanceof Pawn){
            if((movedPiece.getColor() == Color.WHITE && target.getRow() == 0 )||(movedPiece.getColor() == Color.BLACK && target.getRow() == 7 )){
                promoted = (ChessPiece)board.piece(target);
                //@ assert promoted != null;
                promoted = replacepromotedPiece("A");
                //@ assert promoted != null && piecesOnTheBoard.contains(promoted);
            }
        }

        check = (testCheck(opponent(currentPlayer))) ? true : false;

        if (testCheckMate(opponent(currentPlayer))) {
            //@ assert check;
            checkMate = true;
        } else {
            nextTurn();
        }

        // #specialmove en passant
        if (movedPiece instanceof Pawn && (target.getRow() == source.getRow() - 2 || target.getRow() == source.getRow() + 2)) {
            enPassantVulnerable = movedPiece;
        }
        else {
            enPassantVulnerable = null;
        }

        return (ChessPiece) capturedPiece;
    }

    /*@ public normal_behavior
    @ requires promoted != null;
    @ requires type != null && (type.equals("T") || type.equals("A") || type.equals("C") || type.equals("B"));
    @ assignable board.*, piecesOnTheBoard.*;
    @ ensures \result != null;
    @ ensures piecesOnTheBoard.contains(\result);
    @ ensures !piecesOnTheBoard.contains(\old(promoted));
    @ ensures board.piece(\old(promoted).getChessPosition().toPosition()) == \result;
    @
    @ also
    @
    @ public exceptional_behavior
    @ requires promoted == null;
    @ assignable \nothing;
    @ signals_only IllegalStateException;
    @
    @ also
    @
    @ public exceptional_behavior
    @ requires promoted != null;
    @ requires type != null && !type.equals("T") && !type.equals("A") && !type.equals("C") && !type.equals("B");
    @ assignable \nothing;
    @ signals_only InvalidParameterException;
    @*/
    //
    public ChessPiece replacepromotedPiece(String type){
        if(promoted == null){
            throw new IllegalStateException("Não há peça para ser promovida");
        }
        if(!type.equals("T") && !type.equals("A") && !type.equals("C") && !type.equals("B")){
            throw new InvalidParameterException("Tipo invalido de promoção");
        }
        //@ assert promoted != null;
        //@ assert type.equals("T") || type.equals("A") || type.equals("C") || type.equals("B");
        Position position = promoted.getChessPosition().toPosition();
        Piece p = board.removePiece(position);
        piecesOnTheBoard.remove(p);

        ChessPiece newPiece = newPiece(type, promoted.getColor());
        board.placePiece(newPiece,position);
        //@ assert newPiece != null && board.piece(position) == newPiece;
        piecesOnTheBoard.add(newPiece);

        return newPiece;
    }

    /*@ private normal_behavior
    @ requires type != null && color != null;
    @ assignable \nothing;
    @ ensures \result != null;
    @ ensures \result.getColor() == color;
    @ ensures type.equals("B") ==> \result instanceof Bishop;
    @ ensures type.equals("C") ==> \result instanceof Knight;
    @ ensures type.equals("A") ==> \result instanceof Queen;
    @ ensures (!type.equals("B") && !type.equals("C") && !type.equals("A")) ==> \result instanceof Rook;
    @*/
    //
    private /*@ spec_pure @*/ ChessPiece newPiece(String type, Color color) {
        if (type.equals("B")) return new Bishop(board, color);
        if (type.equals("C")) return new Knight(board, color);
        if (type.equals("A")) return new Queen(board, color);
        return new Rook(board, color);
    }

    /*@ private normal_behavior
    @ requires position != null;
    @ requires board.thereIsAPiece(position);
    @ requires board.piece(position) instanceof ChessPiece;
    @ requires currentPlayer == ((ChessPiece) board.piece(position)).getColor();
    @ requires board.piece(position).isThereAnyPossibleMove();
    @ assignable \nothing;
    @
    @ also
    @
    @ private exceptional_behavior
    @ requires position != null;
    @ requires !board.thereIsAPiece(position)
    @ || !(board.piece(position) instanceof ChessPiece)
    @ || currentPlayer != ((ChessPiece) board.piece(position)).getColor()
    @ || !board.piece(position).isThereAnyPossibleMove();
    @ assignable \nothing;
    @ signals_only ChessException;
    @*/
    //
    private void validateSourcePosition(Position position) {
        if (!board.thereIsAPiece(position)) {
            throw new ChessException("Não há nenhuma peça na posição de origem.");
        }
        if (currentPlayer != ((ChessPiece) board.piece(position)).getColor()) {
            throw new ChessException("A peça escolhida não é sua.");
        }
        if (!board.piece(position).isThereAnyPossibleMove()) {
            throw new ChessException("Não há movimentos possíveis para a peça escolhida");
        }
        //@ assert board.thereIsAPiece(position);
        //@ assert currentPlayer == ((ChessPiece) board.piece(position)).getColor();
        //@ assert board.piece(position).isThereAnyPossibleMove();
    }

    /*@ public normal_behavior
    @ requires sourcePosition != null;
    @ assignable \nothing;
    @ ensures \result != null;
    @
    @ also
    @
    @ public exceptional_behavior
    @ requires sourcePosition != null;
    @ assignable \nothing;
    @ signals_only ChessException;
    @*/
    //
    public boolean[][] possibleMoves(ChessPosition sourcePosition) {
        Position position = sourcePosition.toPosition();
        validateSourcePosition(position);
        return board.piece(position).possibleMoves();
    }

    /*@ private normal_behavior
    @ requires board != null;
    @ requires source != null && target != null;
    @ requires board.positionExists(source) && board.positionExists(target);
    @ requires board.piece(source) instanceof ChessPiece;
    @ requires board.piece(target) == null;
    @ requires !undo ==> ((ChessPiece) board.piece(source)).getMoveCount() < Integer.MAX_VALUE;
    @ requires undo ==> ((ChessPiece) board.piece(source)).getMoveCount() > 0;
    @ assignable board.*;
    @ ensures board.piece(source) == null;
    @ ensures board.piece(target) == \old(board.piece(source));
    @*/
    private /*@ helper @*/ void moveCastlingRook(Position source, Position target, boolean undo) {
        ChessPiece rook = (ChessPiece) board.removePiece(source);
        board.placePiece(rook, target);
        if (undo) {
            rook.decreaseMoveCount();
        } else {
            rook.increaseMoveCount();
        }
    }

    /*@ private normal_behavior
    @ requires source != null && target != null;
    @ requires board.piece(source) instanceof ChessPiece;
    @ assignable board.*, piecesOnTheBoard.*, capturedPieces.*;
    @ ensures board.piece(source) == null;
    @ ensures board.piece(target) == \old(board.piece(source));
    @ ensures \result == null || \result instanceof ChessPiece;
    @*/
    //
    private /*@ nullable @*/ Piece makeMove(Position source, Position target) {
        ChessPiece p = (ChessPiece) board.removePiece(source);
        //@ assert p != null;
        p.increaseMoveCount();
        Piece capturedPiece = board.removePiece(target);
        board.placePiece(p, target);
        //@ assert board.piece(target) == p;
        if (capturedPiece != null) {
            piecesOnTheBoard.remove(capturedPiece);
            capturedPieces.add(capturedPiece);
        }

        //#Special move castling king side rook
        if(p instanceof King && target.getColumn() == source.getColumn() + 2){
            Position sourceT = new Position(source.getRow(), source.getColumn() + 3);
            Position targetT = new Position(source.getRow(), source.getColumn() + 1);
            moveCastlingRook(sourceT, targetT, false);
        }
        //#Special move castling queen side rook
        else if(p instanceof King && target.getColumn() == source.getColumn() - 2){
            Position sourceT = new Position(source.getRow(), source.getColumn() - 4);
            Position targetT = new Position(source.getRow(), source.getColumn() - 1);
            moveCastlingRook(sourceT, targetT, false);
        }
        // #specialmove en passant
        if (p instanceof Pawn) {
            if (source.getColumn() != target.getColumn() && capturedPiece == null) {
                Position pawnPosition;
                if (p.getColor() == Color.WHITE) {
                    pawnPosition = new Position(target.getRow() + 1, target.getColumn());
                }
                else {
                    pawnPosition = new Position(target.getRow() - 1, target.getColumn());
                }
                capturedPiece = board.removePiece(pawnPosition);
                capturedPieces.add(capturedPiece);
                piecesOnTheBoard.remove(capturedPiece);
            }
        }

        return capturedPiece;
    }

    /*@ private normal_behavior
    @ requires source != null && target != null;
    @ requires board.piece(target) instanceof ChessPiece;
    @ assignable board.*, piecesOnTheBoard.*, capturedPieces.*;
    @ ensures board.piece(source) == \old(board.piece(target));
    @ ensures board.piece(target) == captured;
    @*/
    //
    private void undoMove(Position source, Position target, /*@ nullable @*/ Piece captured) {
        ChessPiece p = (ChessPiece) board.removePiece(target);
        //@ assert p != null;
        p.decreaseMoveCount();
        board.placePiece(p, source);
        //@ assert board.piece(source) == p;

        if (captured != null) {
            board.placePiece(captured, target);
            capturedPieces.remove(captured);
            piecesOnTheBoard.add(captured);
        }
        //#Special move castling king side rook
        if(p instanceof King && target.getColumn() == source.getColumn() + 2){
            Position sourceT = new Position(source.getRow(), source.getColumn() + 3);
            Position targetT = new Position(source.getRow(), source.getColumn() + 1);
            moveCastlingRook(targetT, sourceT, true);
        }
        //#Special move castling queen side rook
        else if(p instanceof King && target.getColumn() == source.getColumn() - 2){
            Position sourceT = new Position(source.getRow(), source.getColumn() - 4);
            Position targetT = new Position(source.getRow(), source.getColumn() - 1);
            moveCastlingRook(targetT, sourceT, true);
        }

        // #specialmove en passant
        if (p instanceof Pawn) {
            if (source.getColumn() != target.getColumn() && captured == enPassantVulnerable) {
                ChessPiece pawn = (ChessPiece)board.removePiece(target);
                Position pawnPosition;
                if (p.getColor() == Color.WHITE) {
                    pawnPosition = new Position(3, target.getColumn());
                }
                else {
                    pawnPosition = new Position(4, target.getColumn());
                }
                board.placePiece(pawn, pawnPosition);
            }
        }
    }

    /*@ private normal_behavior
    @ requires source != null && target != null;
    @ requires board.piece(source) != null;
    @ requires board.piece(source).possibleMove(target);
    @ assignable \nothing;
    @
    @ also
    @
    @ private exceptional_behavior
    @ requires source != null && target != null;
    @ requires board.piece(source) == null || !board.piece(source).possibleMove(target);
    @ assignable \nothing;
    @ signals_only ChessException;
    @*/
    //
    private void validateTargetPosition(Position source, Position target) {
        if (!board.piece(source).possibleMove(target)) {
            throw new ChessException("A peça escolhida não pode se mover para a posição escolhida");
        }
        //@ assert board.piece(source).possibleMove(target);
    }

    /*@ private normal_behavior
    @ assignable turn, currentPlayer;
    @ ensures turn == \old(turn) + 1;
    @ ensures currentPlayer == opponent(\old(currentPlayer));
    @*/
    private void nextTurn() {
        turn++;
        currentPlayer = (currentPlayer == Color.WHITE) ? Color.BLACK : Color.WHITE;
    }

    /*@ private normal_behavior
    @ requires board != null && piecesOnTheBoard != null;
    @ requires board.getRows() == 8 && board.getColumns() == 8;
    @ requires piece != null;
    @ requires 'a' <= column && column <= 'h';
    @ requires 1 <= row && row <= 8;
    @ assignable board.*, piecesOnTheBoard.*;
    @ ensures piecesOnTheBoard.contains(piece);
    @*/
    //
    private /*@ helper @*/ void placeNewPiece(char column, int row, ChessPiece piece) {
        board.placePiece(piece, new ChessPosition(column, row).toPosition());
        piecesOnTheBoard.add(piece);
    }

    /*@ private normal_behavior
    @ requires color != null;
    @ ensures \result == (color == Color.WHITE ? Color.BLACK : Color.WHITE);
    @*/
    private /*@ spec_public spec_pure @*/ Color opponent(Color color) {
        return (color == Color.WHITE) ? Color.BLACK : Color.WHITE;
    }

    /*@ private normal_behavior
    @ requires color != null;
    @ requires (\exists Piece p; piecesOnTheBoard.contains(p); p instanceof King && ((ChessPiece) p).getColor() == color);
    @ assignable \nothing;
    @ ensures \result != null && \result instanceof King;
    @ ensures \result.getColor() == color;
    @
    @ also
    @
    @ private exceptional_behavior
    @ requires color != null;
    @ requires !(\exists Piece p; piecesOnTheBoard.contains(p); p instanceof King && ((ChessPiece) p).getColor() == color);
    @ assignable \nothing;
    @ signals_only IllegalStateException;
    @*/
    //
    private /*@ spec_pure @*/ ChessPiece king(Color color) {
        List<Piece> list = listColorPieces(color);
        for (Piece p : list) {
            if (p instanceof King) {
                return (ChessPiece) p;
            }
        }
        throw new IllegalStateException("Não existe um rei com a cor " + color);
    }

    /*@ private normal_behavior
    @ requires color != null;
    @ assignable \nothing;
    @ ensures \result != null;
    @ ensures (\forall Piece p; \result.contains(p);
    @ piecesOnTheBoard.contains(p) && p instanceof ChessPiece && ((ChessPiece) p).getColor() == color);
    @*/
    //
    private List<Piece> listColorPieces(Color color) {
        return piecesOnTheBoard.stream()
                .filter(x -> ((ChessPiece) x)
                        .getColor() == color)
                .collect(Collectors.toList());
    }

    /*@ private normal_behavior
    @ requires color != null;
    @ assignable \nothing;
    @*/
    //
    private /*@ spec_public pure @*/ boolean testCheck(Color color) {
        Position kingPosition = king(color).getChessPosition().toPosition();
        List<Piece> opponentPieces = listColorPieces(opponent(color));

        for (Piece p : opponentPieces) {
            boolean[][] mat = p.possibleMoves();
            if (mat[kingPosition.getRow()][kingPosition.getColumn()]) {
                return true;
            }
        }
        return false;
    }

    /*@ private normal_behavior
    @ requires color != null;
    @ assignable \nothing;
    @ ensures \result ==> testCheck(color);
    @*/
    //
    private /*@ spec_public pure @*/ boolean testCheckMate(Color color) {
        if (!testCheck(color)) {
            return false;
        }
        //@ assert testCheck(color);
        List<Piece> list = listColorPieces(color);
        for (Piece p : list) {
            boolean[][] mat = p.possibleMoves();
            for (int i = 0; i < board.getRows(); i++) {
                for (int j = 0; j < board.getColumns(); j++) {
                    if (mat[i][j]) {
                        Position source = ((ChessPiece) p).getChessPosition().toPosition();
                        Position target = new Position(i, j);
                        Piece capturedPiece = makeMove(source, target);
                        boolean testCheck = testCheck(color);
                        undoMove(source, target, capturedPiece);
                        if (!testCheck) {
                            return false;
                        }
                    }
                }
            }
        }
        return true;

    }

    /*@ private normal_behavior
    @ requires board != null && piecesOnTheBoard != null;
    @ requires board.getRows() == 8 && board.getColumns() == 8;
    @ assignable board.*, piecesOnTheBoard.*;
    @ ensures \invariant_for(board);
    @ ensures board.getRows() == 8 && board.getColumns() == 8;
    @ ensures piecesOnTheBoard.size() == 32;
    @*/
    // Esse método em específico cria vários objetos distintos, então é melhor deixar ele com skipesc 
    //@ skipesc
    private /*@ helper @*/ void initialSetup() {
        placeNewPiece('a', 1, new Rook(board, Color.WHITE));
        placeNewPiece('b', 1, new Knight(board, Color.WHITE));
        placeNewPiece('c', 1, new Bishop(board, Color.WHITE));
        placeNewPiece('d', 1, new Queen(board, Color.WHITE));
        placeNewPiece('e', 1, new King(board, Color.WHITE, this));
        placeNewPiece('f', 1, new Bishop(board, Color.WHITE));
        placeNewPiece('g', 1, new Knight(board, Color.WHITE));
        placeNewPiece('h', 1, new Rook(board, Color.WHITE));
        placeNewPiece('a', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('b', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('c', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('d', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('e', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('f', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('g', 2, new Pawn(board, Color.WHITE,this));
        placeNewPiece('h', 2, new Pawn(board, Color.WHITE,this));

        placeNewPiece('a', 8, new Rook(board, Color.BLACK));
        placeNewPiece('b', 8, new Knight(board, Color.BLACK));
        placeNewPiece('c', 8, new Bishop(board, Color.BLACK));
        placeNewPiece('d', 8, new Queen(board, Color.BLACK));
        placeNewPiece('e', 8, new King(board, Color.BLACK, this));
        placeNewPiece('f', 8, new Bishop(board, Color.BLACK));
        placeNewPiece('g', 8, new Knight(board, Color.BLACK));
        placeNewPiece('h', 8, new Rook(board, Color.BLACK));
        placeNewPiece('a', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('b', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('c', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('d', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('e', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('f', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('g', 7, new Pawn(board, Color.BLACK,this));
        placeNewPiece('h', 7, new Pawn(board, Color.BLACK,this));
    }
}